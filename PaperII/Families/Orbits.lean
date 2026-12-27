module

public import PaperII.Families.Moment
public import PaperII.Families.Energy

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset PaperII.IID
variable {G : Type} [Group G]

def pick (x : G) : G := (show ({x,x⁻¹} : Set G).Nonempty from ⟨x,by simp⟩).some

theorem pick_spec (x : G) : pick x = x ∨ pick x = x⁻¹ :=
  Set.mem_insert_iff.mp (show pick x ∈ ({x,x⁻¹} : Set G) from Set.Nonempty.some_mem _)

theorem pick_inv (x : G) : pick x⁻¹ = pick x := by
  unfold pick
  congr 1
  rw [inv_inv,Set.pair_comm]

theorem pick_id (x : G) : pick (pick x) = pick x := by
  rcases pick_spec x with h|h
  · rw [h,h]
  · rw [h,pick_inv,h]

theorem pick_ne {x : G} (hx : x ≠ 1) : pick x ≠ 1 := by
  rcases pick_spec x with h|h
  · exact h.symm ▸ hx
  · exact h.symm ▸ inv_ne_one.mpr hx

variable [DecidableEq G]

def decodeBits (Z : Finset G) : Colouring G :=
  ⟨fun x => decide (pick x.val ∉ Z),fun x => by simp [pick_inv]⟩

def bitSet (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  univ.filter (fun x : G => x ≠ 1 ∧ pick x = x)

theorem decode_inj [Fintype G] {Z W : Finset G} (hz : Z ⊆ bitSet G) (hw : W ⊆ bitSet G)
    (e : decodeBits Z = decodeBits W) : Z = W := by
  ext x
  by_cases h : x ∈ bitSet G
  · obtain ⟨_,hn,he⟩ := mem_filter.mp h
    have ht := congrFun (congrArg Subtype.val e) (⟨x,hn⟩ : {g : G // g ≠ 1})
    simpa [decodeBits,he] using ht
  · exact iff_of_false (fun a => h (hz a)) (fun a => h (hw a))

theorem all_bits [Fintype G] : Nat.card (Colouring G) ≤ (bitSet G).powerset.card := by
  let D := (bitSet G).powerset
  let f : D → Colouring G := fun Z => decodeBits Z.val
  have onto : Function.Surjective f := by
    intro c
    let b : G → Bool := fun x => if h : x ≠ 1 then c.val ⟨x,h⟩ else false
    let Z := (bitSet G).filter (fun x => b x = false)
    refine ⟨⟨Z,mem_powerset.mpr (filter_subset _ _)⟩,Subtype.ext ?_⟩
    funext x
    have hm : pick x.val ∈ bitSet G :=
      mem_filter.mpr ⟨mem_univ _,pick_ne x.property,pick_id _⟩
    have hb : b (pick x.val) = c.val x := by
      rcases pick_spec x.val with h|h
      · rw [h]; simp [b,x.property]
      · rw [h]; simp [b,inv_ne_one.mpr x.property,c.property x]
    change decide (pick x.val ∉ Z) = c.val x
    simp [Z,hm,hb]
  exact (Nat.card_le_card_of_surjective f onto).trans_eq
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe D))

variable {X Y : Type} [CommGroup X] [CommGroup Y]

def graphHom (u : X × Y →* G) (f : X →* Y) : X →* G :=
  u.comp ((MonoidHom.id X).prod f)

def demands (u : X × Y →* G) (D : Finset X) (f : X →* Y) :=
  (D.image (fun x => pick (graphHom u f x))).erase 1

theorem demands_sub [Fintype G] (u : X × Y →* G) (D : Finset X) (f : X →* Y) :
    demands u D f ⊆ bitSet G := by
  intro z hz
  obtain ⟨hn,he⟩ := mem_erase.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨mem_univ _,hn,pick_id _⟩

theorem demand_point {u : X × Y →* G} {D : Finset X} {f : X →* Y} {z : G}
    (hz : z ∈ demands u D f) : ∃ x : X, u (x,f x) = z := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_erase.mp hz).2
  rcases pick_spec (graphHom u f x) with he|he
  · exact ⟨x,he.symm⟩
  · exact ⟨x⁻¹,(map_inv (graphHom u f) x).trans he.symm⟩

theorem overlap [Finite X] (u : X × Y →* G) (hu : Function.Injective u)
    (D : Finset X) (f g : X →* Y) :
    (demands u D f ∩ demands u D g).card < Nat.card (f/g).ker := by
  classical
  let K := (f/g).ker
  let _ := Fintype.ofFinite K
  let T := (univ : Finset K).image (fun x => graphHom u f x.val)
  have h1 : 1 ∈ T := mem_image.mpr ⟨1,mem_univ _,map_one (graphHom u f)⟩
  have sub : demands u D f ∩ demands u D g ⊆ T.erase 1 := by
    intro z hz
    obtain ⟨hf,hg⟩ := mem_inter.mp hz
    obtain ⟨x,hx⟩ := demand_point hf
    obtain ⟨y,hy⟩ := demand_point hg
    obtain ⟨e,e'⟩ := Prod.mk.inj (hu (hx.trans hy.symm))
    subst y
    have h : x ∈ K := MonoidHom.mem_ker.mpr (by rw [MonoidHom.div_apply,div_eq_one]; exact e')
    exact mem_erase.mpr ⟨(mem_erase.mp hf).1,mem_image.mpr ⟨⟨x,h⟩,mem_univ _,hx⟩⟩
  apply (card_le_card sub).trans_lt
  apply (card_erase_lt_of_mem h1).trans_le
  exact card_image_le.trans_eq (card_univ.trans Nat.card_eq_fintype_card.symm)

theorem graph_event [Fintype G] (u : X × Y →* G) (hu : Function.Injective u)
    (B D : Finset X) (sub : ∀ x ∈ B, ∀ y ∈ B, x⁻¹*y ∈ D)
    {m : ℕ} (hm : m ≤ B.card) (f : X →* Y) {Z : Finset G}
    (hZ : Z ∈ good (bitSet G) (demands u D f)) : Event m (decodeBits Z) := by
  have hi : Function.Injective (graphHom u f) :=
    fun _ _ e => congrArg Prod.fst (hu e)
  refine ⟨B.image (graphHom u f),by rw [card_image_of_injective _ hi]; exact hm,true,?_⟩
  intro a ha b hb hne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply decide_eq_true
  intro h
  apply disjoint_left.mp (mem_filter.mp hZ).2 h
  apply mem_erase.mpr
  refine ⟨pick_ne (fun e => hne (inv_mul_eq_one.mp e)),?_⟩
  exact mem_image.mpr ⟨x⁻¹*y,sub x hx y hy,by rw [map_mul,map_inv]⟩

theorem graph_probability [Finite G] [Finite X] [Finite Y] {p k s r : ℕ} [Fact p.Prime]
    (hx : Nat.card X = p^k) (hy : Nat.card Y = p^s)
    (hi : Nat.card (X →* Y) = p^(s*k)) (hr : 2^64 ≤ r)
    (hk : k = Nat.clog p (targetM r)) (hs : k+s = r)
    (u : X × Y →* G) (hu : Function.Injective u)
    (B D : Finset X) (sub : ∀ x ∈ B, ∀ y ∈ B, x⁻¹*y ∈ D)
    (hb : r * Nat.log 2 r / 80 ≤ B.card) (hd : D.card ≤ 2*targetM r) :
    Nat.card (Colouring G) ≤ Nat.card {c : Colouring G // Event (r*Nat.log 2 r/80) c} * 2 := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Finite (X →* Y) := Finite.of_injective
    (fun f : X →* Y => (f : X → Y)) DFunLike.coe_injective
  let _ := Fintype.ofFinite (X →* Y)
  rw [Nat.card_eq_fintype_card] at hi
  let S := demands u D
  let P := univ.biUnion (fun i => good (bitSet G) (S i))
  have b : ∀ i, ∑ j, 2^(S i ∩ S j).card ≤ 2 * Fintype.card (X →* Y) := by
    intro i
    apply graph_budget hx hy hi hr hk hs i
    intro j
    refine ⟨overlap u hu D i j,?_⟩
    exact (card_le_card inter_subset_left).trans
      (card_erase_le.trans (card_image_le.trans hd))
  have hP (Z : P) : Z.val ⊆ bitSet G ∧ Event (r*Nat.log 2 r/80) (decodeBits Z.val) := by
    obtain ⟨i,_,he⟩ := mem_biUnion.mp Z.property
    exact ⟨mem_powerset.mp (mem_filter.mp he).1,graph_event u hu B D sub hb i he⟩
  let f : P → {c : Colouring G // Event (r*Nat.log 2 r/80) c} :=
    fun Z => ⟨decodeBits Z.val,(hP Z).2⟩
  have hf : Function.Injective f := by
    intro Z W h
    exact Subtype.ext (decode_inj (hP Z).1 (hP W).1
      (congrArg (fun c : {c : Colouring G // Event (r*Nat.log 2 r/80) c} => c.val) h))
  apply (all_bits (G := G)).trans
  apply (bit_union _ _ (demands_sub u D) b).trans
  apply Nat.mul_le_mul_right
  exact le_trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe P)).ge
    (Nat.card_le_card_of_injective f hf)
end PaperII.Families
