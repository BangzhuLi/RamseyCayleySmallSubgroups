module

public import PaperII.Families.Orbits
public import PaperII.Families.Tower

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset PaperII.IID
open scoped Classical
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def delta (A : Finset G) := (A ×ˢ A).image (fun z => z.1⁻¹*z.2)

def supportBits (A : Finset G) := ((delta A).image pick).erase 1

omit [Fintype G] in
theorem support_size (A : Finset G) :
    (delta A).card ≤ 2 * (supportBits A).card + 1 := by
  let S := supportBits A
  have h : delta A ⊆ insert 1 (S ∪ S.image Inv.inv) := by
    intro x hx
    by_cases e : x = 1
    · exact mem_insert.mpr (Or.inl e)
    have he : pick x ∈ S := mem_erase.mpr ⟨pick_ne e,mem_image_of_mem pick hx⟩
    apply mem_insert_of_mem
    rcases pick_spec x with hf|hf
    · exact mem_union_left _ (hf ▸ he)
    · exact mem_union_right _ (mem_image.mpr ⟨pick x,he,by rw [hf,inv_inv]⟩)
  apply (card_le_card h).trans
  apply (card_insert_le _ _).trans
  rw [two_mul]
  exact Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

omit [Fintype G] in
theorem bad_encoding (A Z : Finset G) (h : Bad (decodeBits Z) A) :
    Disjoint Z (supportBits A) ∨ supportBits A ⊆ Z := by
  obtain ⟨b,hb⟩ := h
  have he (x : G) (hx : x ∈ supportBits A) : decide (x ∉ Z) = b := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hj⟩ := mem_product.mp hh
    exact hb i hi j hj (by
      intro e; subst j
      simp only [inv_mul_cancel] at hne
      exact hne (by rcases pick_spec (1:G) with u|u <;> simpa using u))
  cases b with
  | false =>
    right
    intro x hx
    simpa using he x hx
  | true =>
    left
    exact disjoint_left.mpr fun x hx hy => (show x ∉ Z by simpa using he x hy) hx

theorem bad_bound (A : Finset G) :
    ((bitSet G).powerset.filter (fun Z => Bad (decodeBits Z) A)).card *
      2^(supportBits A).card ≤ 2*(bitSet G).powerset.card := by
  classical
  let U := bitSet G
  let S := supportBits A
  have hs : S ⊆ U := by
    intro x hx
    obtain ⟨h,he⟩ := mem_erase.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _,h,pick_id _⟩
  let V := (U \ S).powerset
  have sub : U.powerset.filter (fun Z => Bad (decodeBits Z) A) ⊆
      V ∪ V.image (fun T => T ∪ S) := by
    intro Z hz
    obtain ⟨hZ,hb⟩ := mem_filter.mp hz
    have hh := mem_powerset.mp hZ
    rcases bad_encoding A Z hb with h|h
    · exact mem_union_left _ (mem_powerset.mpr (fun _ hx => mem_sdiff.mpr
        ⟨hh hx,disjoint_left.mp h hx⟩))
    · refine mem_union_right _ (mem_image.mpr ⟨Z \ S,
        mem_powerset.mpr (sdiff_subset_sdiff hh (Finset.Subset.refl S)),?_⟩)
      exact sdiff_union_of_subset h
  have h : (V ∪ V.image (fun T => T ∪ S)).card ≤ 2*V.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans h)).trans
  change 2 * (U \ S).powerset.card * 2^S.card ≤ 2*U.powerset.card
  rw [card_powerset,card_powerset,Nat.mul_assoc,← pow_add,card_sdiff_add_card_eq_card hs]

def badPool (A : Finset G) := (bitSet G).powerset.filter (fun Z => Bad (decodeBits Z) A)

def layerCost (m j : ℕ) := (j+1)*(m/8)

/-- Deterministic family of witnesses, numbered from zero (small differences).
No colours, tail bounds or random choices occur in this statement. -/
def WitnessCover (G : Type) [Group G] [DecidableEq G] (m : ℕ) : Prop :=
  ∃ W : ℕ → Finset (Finset G),
    (∀ j ≤ m, (W j).card ≤ 2^layerCost m j ∧
      ∀ A ∈ W j, 4*layerCost m j ≤ (delta A).card) ∧
    ∀ A : Finset G, A.card = m → ∃ j ≤ m, ∃ B ∈ W j, B ⊆ A

theorem layer_bound (W : Finset (Finset G)) {m j : ℕ}
    (hw : W.card ≤ 2^layerCost m j)
    (hd : ∀ A ∈ W, 4*layerCost m j ≤ (delta A).card) :
    (W.biUnion badPool).card * 2^(m/8) ≤ 2*(bitSet G).powerset.card := by
  let w := layerCost m j
  let n := (bitSet G).powerset.card
  have hA (A) (ha : A ∈ W) : (badPool A).card * 2^(w+w) ≤ 2*n := by
    have hh := hd A ha
    have hu := support_size A
    have he : w+w ≤ (supportBits A).card := by dsimp [w]; omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)).trans (bad_bound A)
  have hsum : (W.biUnion badPool).card * 2^(w+w) ≤ 2^w * (2*n) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum hA).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hw
  have hl : m/8 ≤ w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl)).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^w by positivity)
  rw [Nat.mul_assoc,← pow_add,Nat.mul_comm _ (2^w)]
  exact hsum

theorem witness_success (m : ℕ) (hm : 4096 ≤ m) (cover : WitnessCover G m) :
    ∃ c : Colouring G, ∀ A : Finset G, Bad c A → A.card < m := by
  obtain ⟨W,hw,hc⟩ := cover
  let V := (bitSet G).powerset
  let L (j : ℕ) := (W j).biUnion badPool
  let T := (range (m+1)).biUnion L
  have hcard : T.card * 2^(m/8) ≤ (m+1)*(2*V.card) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    have bound (j) (hj : j ∈ range (m+1)) : (L j).card * 2^(m/8) ≤ 2*V.card := by
      obtain ⟨h1,h2⟩ := hw j (Nat.le_of_lt_succ (mem_range.mp hj))
      exact layer_bound _ h1 h2
    simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum bound
  have hlt : T.card < V.card := by
    have hn : 0 < V.card := by simp [V]
    have he := error_budget m 1 hm
    have ht : (m+1)*2 < 2^(m/8) := by omega
    apply Nat.lt_of_mul_lt_mul_right (a := 2^(m/8))
    exact hcard.trans_lt (by nlinarith [Nat.mul_lt_mul_of_pos_left ht hn])
  obtain ⟨Z,hz,ht⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨decodeBits Z,fun A ha => ?_⟩
  by_contra! h
  obtain ⟨A',hs,he⟩ := exists_subset_card_eq h
  obtain ⟨j,hj,B,hB,hBA⟩ := hc A' he
  apply ht
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),
    mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨hz,?_⟩⟩⟩
  obtain ⟨b,hb⟩ := ha
  exact ⟨b,fun x hx y hy => hb x (hs (hBA hx)) y (hs (hBA hy))⟩

def TowerCover : Prop :=
  ∀ n : ℕ, 1 ≤ n → WitnessCover (Tower n) (2^128 * Nat.log 2 (Nat.card (Tower n)))

theorem question12_6_of_cover (h : TowerCover) : Question12_6 := by
  refine ⟨2^128,by decide,fun n hn => ?_⟩
  have hm : 4096 ≤ 2^128 * Nat.log 2 (Nat.card (Tower n)) :=
    (show 4096 ≤ 2^128 by decide).trans (Nat.le_mul_of_pos_right _
      ((Nat.one_le_pow _ _ (by decide : 0 < 2)).trans (tower_scale n hn)))
  obtain ⟨c,hc⟩ := witness_success _ hm (h n hn)
  refine ⟨c,fun A hA => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (Nat.log 2 (Nat.card (Tower n)):ℝ) ≤ Real.logb 2 (Nat.card (Tower n))
      from Real.natLog_le_logb _ 2) (Nat.cast_nonneg (2^128)))
  exact_mod_cast (hc A hA).le

end PaperII.Families
