module

public import PaperII.Decode
public import PaperII.Count
public import Ramsey.Words

@[expose] public section

namespace PaperII.IID
open Ramsey Ramsey.Transfer Ramsey.Words Ramsey.Growth Ramsey.Tree Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {G : Type} [Group G] [DecidableEq G]

def expand (Z X : Finset G) := times (times Z (rev Z)) X

theorem completion {A B Z : Finset G} {j : ℕ} (h : 0 < A.card)
    (hb : B ⊆ A) (hc : A.card ≤ 4*B.card) (hz : B ⊆ Z)
    (hd : (diff A).card ≤ j*A.card) :
    ∃ X : Finset G, X.Nonempty ∧ X.card ≤ 4*j ∧ A ⊆ expand Z X := by
  have hbp : 0 < B.card := by omega
  obtain ⟨X,_,hsize,hcov⟩ := maximal_family A B (card_pos.mp hbp) (fun x y => y⁻¹*x)
    (fun _ _ _ he => inv_injective (mul_right_cancel he))
  have he : X.card * B.card ≤ (diff A).card := by
    apply hsize.trans
    apply card_le_card
    intro z h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
    exact mem_diff_of_mem (hb (mem_product.mp hp).2) (mem_product.mp hp).1
  obtain ⟨a,ha⟩ := card_pos.mp h
  obtain ⟨x,hx,_⟩ := hcov a ha
  refine ⟨X,⟨x,hx⟩,Nat.le_of_mul_le_mul_right ?_ hbp,?_⟩
  · exact (he.trans hd).trans ((Nat.mul_le_mul_left j hc).trans_eq (by ring))
  · intro a ha
    obtain ⟨x,hx,s,hs,t,ht,he⟩ := hcov a ha
    refine mem_times.mpr ⟨_,mem_times.mpr ⟨s,hz hs,_,mem_image_of_mem Inv.inv (hz ht),rfl⟩,x,hx,?_⟩
    rw [mul_assoc,← he,mul_inv_cancel_left]

variable [Fintype G]

def perLabel (n j s : ℕ) (D S : Finset G) : Finset (Finset G) :=
  univ.biUnion fun x =>
    (runs D S n s {x}).biUnion fun R =>
      (seedPool univ (4*j)).image (expand (times D R))

def perDict (n j s q : ℕ) (D : Finset G) : Finset (Finset G) :=
  ((seedPool univ q).filter (fun S : Finset G => S.card ≤ n)).biUnion (perLabel n j s D)

theorem perDict_cost {n : ℕ} (hn : 2 ≤ n) (j s q : ℕ) {D : Finset G}
    (hd : D.card ≤ n^4) :
    (perDict n j s q D).card ≤ (Fintype.card G)^q *
      (Fintype.card G * ((n^11)^s * (Fintype.card G)^(4*j))) := by
  refine union_cost _ _ ((card_filter_le _ _).trans ((seedPool_card _ _).trans_eq
    (by rw [card_univ]))) ?_
  intro S hS
  refine union_cost _ _ card_univ.le ?_
  intro x _
  refine union_cost _ _ (runs_cost hn hd (mem_filter.mp hS).2 _ _) ?_
  intro R _
  exact card_image_le.trans ((seedPool_card _ _).trans_eq (by rw [card_univ]))

def labelsCost (j s : ℕ) := 1+2*(400*j+1536*(Nat.log 2 s+1))

theorem perDict_covers {n j s q : ℕ} {A D : Finset G} (p : G → G)
    (hm : 64 ≤ A.card) (hj : 1 ≤ j) (hja : j ≤ A.card) (hjn : 4*j ≤ n)
    (hd : (diff A).card ≤ j * A.card) (hp : ∀ a ∈ A, a * (p a)⁻¹ ∈ D)
    (hds : D.card ≤ n^4) (hs : (A.image p).card ≤ s) (hsn : s ≤ n)
    (hl : labelsCost j s ≤ q) (hqn : q ≤ n) :
    ∃ Y ∈ perDict n j s q D, Y.card ≤ n^12 ∧ A ⊆ Y := by
  obtain ⟨B,S,hb,hc,hsne,hsc,hi,hconn⟩ := piece_giant p hm hj hja hd
  have hsq : S.card ≤ q := by
    apply hsc.trans
    have := Nat.log_mono_right (b := 2) hs
    unfold labelsCost at hl
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left 1536 (Nat.add_le_add_right this 1)) _)) 1) hl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨R,hr,hrn,hbr⟩ := recover hp hb hi x hx (hconn x hx) (hs.trans hsn)
    s {p x} (singleton_subset_iff.mpr (mem_image_of_mem p (hb hx))) (mem_singleton_self _)
    (by omega)
  obtain ⟨X,hX,hXc,hXA⟩ := completion (by omega) hb hc hbr hd
  refine ⟨expand (times D R) X,?_,?_,hXA⟩
  · refine mem_biUnion.mpr ⟨S,mem_filter.mpr
      ⟨seedPool_mem hsne (subset_univ _) hsq,hsq.trans hqn⟩,?_⟩
    exact mem_biUnion.mpr ⟨p x,mem_univ _,mem_biUnion.mpr ⟨R,hr,
      mem_image.mpr ⟨X,seedPool_mem hX (subset_univ _) hXc,rfl⟩⟩⟩
  · have hZ := (prod_size D R).trans (Nat.mul_le_mul hds hrn)
    calc
      _ ≤ ((n^4*n)*(n^4*n))*n := (prod_size _ _).trans (Nat.mul_le_mul
        ((prod_size _ _).trans (Nat.mul_le_mul hZ ((rev_size _).trans hZ))) (hXc.trans hjn))
      _ = n^11 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem finite_cover {n a j m s q r w B : ℕ} {K : Finset (Subgroup G)}
    (hn : 2 ≤ n) (hm : 64 ≤ m) (hj : 1 ≤ j) (hja : j ≤ m) (hjn : 4*j ≤ n)
    (hB : 256*j^15*m ≤ B) (hBn : B ≤ n^2)
    (hs : 4*j^3*w ≤ s) (hsn : s ≤ n) (hl : labelsCost j s ≤ q) (hqn : q ≤ n)
    (hK : CoversKernels K B)
    (hstruct : StructureInput G (129*j^10) r w)
    (hcost : ((r+1) * (K.card * (Fintype.card G * (B+1))^r)) *
      (Fintype.card G^q * (Fintype.card G * ((n^11)^s * Fintype.card G^(4*j)))) ≤
        2^(a*j*n)) : Cover G n a m j := by
  let P := errorPool K r B
  let Q := P.biUnion (perDict n j s q)
  have hD (D) (hd : D ∈ P) : D.card ≤ n^4 := by
    exact (errorPool_size hd).trans ((Nat.pow_le_pow_left hBn 2).trans_eq (by ring))
  refine ⟨Q.filter (fun Y => Y.card ≤ n^12), (card_filter_le _ _).trans
    ((union_cost P _ (errorPool_card K r B)
      (fun D hd => perDict_cost hn j s q (hD D hd))).trans hcost),
      fun _ h => (mem_filter.mp h).2, ?_⟩
  intro A hA
  obtain ⟨_,ha,hd⟩ := mem_batch.mp hA
  rw [← ha] at hm hja hd hB
  obtain ⟨D,hDP,rep,_,hr,hrep⟩ :=
    small_doubling_partition hstruct hK A (by omega) hj hd hB
  let p : G → G := fun x => if h : x ∈ A then (rep ⟨x,h⟩).val else x
  have hp (x : G) (hx : x ∈ A) : p x = (rep ⟨x,hx⟩).val := by simp [p,hx]
  have hc : (A.image p).card ≤ s := by
    refine (card_le_card (show A.image p ⊆ (univ.image rep).image Subtype.val from ?_)).trans
      (card_image_le.trans (hr.trans hs))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mem_image_of_mem rep (mem_univ ⟨x,hx⟩),(hp _ hx).symm⟩
  have he (x : G) (hx : x ∈ A) : x * (p x)⁻¹ ∈ D := by
    rw [hp x hx]
    exact hrep ⟨x,hx⟩
  obtain ⟨Y,hY,hsize,hsub⟩ := perDict_covers p hm hj hja hjn hd he (hD D hDP) hc hsn hl hqn
  exact ⟨Y,mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hDP,hY⟩,hsize⟩,hsub⟩
end
end PaperII.IID
