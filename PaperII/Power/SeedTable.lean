module

public import PaperII.Power.Giant

@[expose] public section

noncomputable section
open scoped Classical
open Finset Ramsey.Growth
namespace PaperII.Power.Geo
variable {G : Type*} [Group G] [Fintype G] {X Y D : Finset G} {n j s : ℕ}

/-- The public table has no arguments for X, Y, their pairing, the
component, its partition or the random sample. -/
def table (n j s : ℕ) (D : Finset G) :=
  (listings G (min (names j s) (n^3))).biUnion fun U =>
    univ.biUnion fun x =>
      (runs D (quotients U) n s {x}).image (times D)

theorem table_cost (hn : 2 ≤ n) (j s : ℕ) (hd : D.card ≤ n^4) :
    (table n j s D).card ≤ Fintype.card G ^ (names j s + 1) * (n^16)^s := by
  rw [pow_succ,mul_assoc]
  apply union_cost
  · rw [listings_cost,listCost]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right Fintype.card_pos
      ((min_le_left ..).trans (min_le_left ..)))
  intro U hu
  have hU : U.card ≤ n^3 := (mem_powersetCard.mp hu).2.le.trans
    ((min_le_left ..).trans (min_le_right ..))
  have hS : (quotients U).card ≤ n^6 :=
    (prod_size ..).trans ((Nat.mul_le_mul hU ((rev_size _).trans hU)).trans_eq (by ring))
  exact union_cost _ _ card_univ.le fun x _ => card_image_le.trans (runs_cost hn hd hS s {x})

theorem table_hits (hn : 128 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n)
    (hx : X.card = n) (hy : Y.card = n) (hd : (cross X Y).card ≤ j*n)
    (p : G → G) (hs : (X.image p).card ≤ s) (hp : ∀ a ∈ X, a*(p a)⁻¹ ∈ D) :
    ∃ Z ∈ table n j s D, Z.card ≤ D.card*n ∧ Seed X Y Z n := by
  obtain ⟨U,hu,B,hb,hbc,h⟩ := giant hn hj hj' hx hy hd p hs
  obtain ⟨V,inc,hV,eq⟩ := exists_subsuperset_card_eq (subset_univ U)
    (le_min hu (card_le_univ U)) (by rw [card_univ]; exact min_le_right _ _)
  obtain ⟨x,hxB⟩ := card_pos.mp (show 0 < B.card by omega)
  have hc : (X.image p).card ≤ n := card_image_le.trans_eq hx
  obtain ⟨R,hr,hsize,hsub⟩ := recover hp hb (symmetric V) x hxB (h V inc x hxB) hc s {p x}
    (singleton_subset_iff.mpr (mem_image_of_mem p (hb hxB))) (mem_singleton_self _) (by omega)
  exact ⟨times D R,mem_biUnion.mpr ⟨V,mem_powersetCard.mpr ⟨hV,eq⟩,
    mem_biUnion.mpr ⟨p x,mem_univ _,mem_image_of_mem _ hr⟩⟩,
    (prod_size ..).trans (Nat.mul_le_mul_left _ hsize),B,hsub,hbc,Or.inl hb⟩

theorem time_cost (n s : ℕ) : (n^16)^s ≤ 2^(16*s*width n) := by
  rw [← pow_mul,mul_comm (16*s),pow_mul 2]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _

def largeTable (G : Type*) [Group G] [Fintype G] (n j : ℕ) : Finset (Finset G) :=
  table n j n {1}

theorem large_card (G : Type*) [Group G] [Fintype G] (hn : 128 ≤ n) (j : ℕ) :
    (largeTable G n j).card ≤ largeLimit (Fintype.card G) n 1537 j := by
  refine (table_cost (G := G) (D := {1}) (show 2 ≤ n by omega) j n ?_).trans ?_
  · rw [card_singleton]; exact Nat.pow_pos (by omega)
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right Fintype.card_pos
    unfold names width
    omega
  exact (time_cost ..).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by omega)))

theorem large_hits (hn : 128 ≤ n) (hj : j ∈ Icc 1 n)
    (t : Layer X Y n j) :
    ∃ Z ∈ largeTable G n j, Z.card ≤ 2*n ∧ Seed X Y Z n := by
  obtain ⟨Z,hz,hc,h⟩ := table_hits (D := {1}) hn (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    t.1 t.2.1 t.2.2.2.2.2 id (card_image_le.trans_eq t.1) (by simp)
  rw [card_singleton,one_mul] at hc
  exact ⟨Z,hz,by omega,h⟩

theorem large_raw (G : Type*) [Group G] [Fintype G] (hn : 128 ≤ n) (hj : j ∈ Icc 1 n) :
    Raw G n j (2*n) (largeLimit (Fintype.card G) n 1537 j) :=
  ⟨largeTable G n j,large_card G hn j,fun _ _ => large_hits hn hj⟩

end PaperII.Power.Geo
