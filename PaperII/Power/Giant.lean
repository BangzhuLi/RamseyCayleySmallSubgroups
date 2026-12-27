module

public import PaperII.Power.Refined
public import PaperII.Power.TreeDecode

@[expose] public section

noncomputable section
open scoped Classical
open Finset Ramsey.Growth
namespace PaperII.Power.Geo
variable {G : Type*} [Group G] {X Y : Finset G} {n j s : ℕ}

def quotients (U : Finset G) := times U (rev U)

lemma quotient_mem {U : Finset G} {a b : G} (ha : a ∈ U) (hb : b ∈ U) :
    a*b⁻¹ ∈ quotients U :=
  mem_times.mpr ⟨a,ha,_,mem_image_of_mem Inv.inv hb,rfl⟩

lemma symmetric (U : Finset G) : ∀ g ∈ quotients U, g⁻¹ ∈ quotients U := by
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_times.mp hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  simpa only [mul_inv_rev,inv_inv] using quotient_mem hz hx

def names (j s : ℕ) := 802*j + 1536*width s

/-- A directed edge uses the label of the cross pair and the inverse
of the endpoint's matching label, in that order. Only names in U are sent. -/
theorem giant (hn : 128 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n)
    (hx : X.card = n) (hy : Y.card = n) (hd : (cross X Y).card ≤ j*n)
    (p : G → G) (hs : (X.image p).card ≤ s) :
    ∃ U : Finset G, U.card ≤ min (names j s) (n^3) ∧
      ∃ B ⊆ X, n ≤ 8*B.card ∧ ∀ V : Finset G, U ⊆ V →
        ∀ x ∈ B, ∀ y ∈ B, Relation.EqvGen (link X (quotients V) p) x y := by
  obtain ⟨A,ha,hm,r,hr,hr',T,ht,he⟩ := matching (by omega) hx hy hd
  have han := (card_le_card ha).trans_eq hx
  let k := min (2*j) A.card
  have hk : 1 ≤ k := by unfold k; omega
  have hka : k ≤ A.card := min_le_right .. 
  have hkj : k ≤ 2*j := min_le_left ..
  have hdc : (cross A (A.image r)).card ≤ k*A.card := by
    unfold k; rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    apply le_min
    · have hsub : cross A (A.image r) ⊆ cross X Y :=
        image_mono _ (product_subset_product ha hr')
      exact ((card_le_card hsub).trans hd).trans
        ((Nat.mul_le_mul_left j hm).trans_eq (by ring))
    exact card_image_le.trans (by rw [card_product,card_image_of_injOn hr])
  obtain ⟨f,bal,lab⟩ := refine_cross A r hr k hk hka hdc
  obtain ⟨B,S,hb,hc,_,hS,hB⟩ := Ramsey.Pieces.giant p bal (by omega) hk
  let U := S.image Prod.fst ∪ T
  have hu : U.card ≤ 400*k + 1536*width (A.image p).card + 2*j :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hS) ht)
  refine ⟨U,le_min ?_ ?_,B,hb.trans ha,by omega,?_⟩
  · have hq : width (A.image p).card ≤ width s :=
      Nat.add_le_add_right (Nat.log_mono_right ((card_le_card (image_mono _ ha)).trans hs)) _
    unfold names
    omega
  · have hq : width (A.image p).card ≤ n :=
      (Nat.add_le_add_right (Nat.log_mono_right (card_image_le.trans han)) 1).trans
        (Nat.log_lt_self 2 (by omega))
    have hcub : 2338*n ≤ n^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ ((show 2338 ≤ (128:ℕ)^2 by decide).trans
        (Nat.pow_le_pow_left hn _))
    omega
  intro V huv x hx' y hy'
  refine Relation.EqvGen.mono ?_ _ _ (hB x hx' y hy')
  intro a b hab
  refine ⟨ha hab.1,ha hab.2.1,?_⟩
  rcases hab.2.2 with h|h
  · have hl : a⁻¹*r b ∈ V := huv (mem_union_left _
      (mem_image.mpr ⟨_,h,lab a b⟩))
    have hm' := huv (mem_union_right _ (he b hab.2.1))
    exact Or.inr (by simpa [mul_assoc] using quotient_mem hl hm')
  exact Or.inl h
end PaperII.Power.Geo
