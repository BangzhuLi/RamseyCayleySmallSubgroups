module

public import PaperII.Power.GeoTransfer

@[expose] public section

noncomputable section
open scoped Classical
open Finset Ramsey.Gupta
namespace PaperII.Power.Geo
universe v
variable {G : Type v} [Group G] [Fintype G] {n K A a d : ℕ}

theorem geometry (hn : 128 ≤ n) (small : ∀ j ∈ Icc 1 n, j ≤ boundary K n →
    SmallAt G n j (n^A) (smallLimit (Fintype.card G) n A a d j)) :
    Nonempty (Geometry G n (boundary K n) (seedSize n K A)
      (seedCount (Fintype.card G) n K 1537 A a d)) := by
  unfold SmallAt at small
  choose! F hF using small
  refine ⟨⟨F,largeTable G n,?_,?_,?_,?_⟩⟩
  · intro j hj hs I
    rw [seedCount,ite_eq_left hs]
    exact (hF j hj hs).1 I
  · intro j _ hl
    rw [seedCount,ite_eq_right (not_le.mpr hl)]
    exact large_card G hn j
  · intro j hj hs X Y t
    rw [seedSize,ite_eq_left hs]
    exact (hF j hj hs).2 X Y t.1 t.2.1 t.2.2.2.2.2
  · intro j hj hl X Y t
    rw [seedSize,ite_eq_right (not_le.mpr hl)]
    exact large_hits hn hj t

theorem geometric_of_box (box : GlobalWordBox) : GeometricInput.{v} := by
  apply input_of_canonical
  refine ⟨1537,fun K _ => ?_⟩
  obtain ⟨a,R,hR⟩ := rates 11560000 23120000 (by decide) (by decide)
  obtain ⟨n₀,hcap⟩ := cap_eventual K
  refine ⟨coefficient R,a,23120000,max 128 n₀,?_⟩
  intro n hn G _ _ _
  apply geometry (by omega)
  intro j hj hs
  obtain ⟨hr,hs',hw⟩ := hR j (mem_Icc.mp hj).1
  apply lift_small
  intro H _ _ eq
  rw [← eq]
  have hk : 1 ≤ 129*(j^2)^10 :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (mem_Icc.mp hj).1))
  exact small_of_structure (by omega) hj (hcap n (by omega) j hs) hr hs' hw
    (structure_of_global box _ hk)

end PaperII.Power.Geo
