module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.GroupTheory.Coset.Basic

@[expose] public section

namespace PaperII.Families
open Matrix Finset
set_option autoImplicit false
variable {F D U I : Type*} [Field F] [Fintype D] [DecidableEq D]
  [Fintype U] [Fintype I]

/-- Expand only along the columns indexed by D. Repeated choices contribute zero. -/
theorem det_rect (A : Matrix D U F) (B : Matrix U D F) :
    (A * B).det = ∑ f : D → U, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, submatrix_apply, id_eq, Finset.sum_mul, prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

/-- Rank bound for a family of splittings. No decomposition of an induced module. -/
theorem det_separation (A : I → Matrix D U F) (B : I → Matrix U D F)
    (diag : ∀ i, A i * B i = 1)
    (offdiag : ∀ i j, i ≠ j → (A i * B j).det = 0) :
    Fintype.card I ≤ Fintype.card U ^ Fintype.card D := by
  classical
  let X : Matrix I (D → U) F := Matrix.of fun i f => ((A i).submatrix id f).det
  let Y : Matrix (D → U) I F := Matrix.of fun f j => ∏ a, B j (f a) a
  have xy : X * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ f : D → U, ((A i).submatrix id f).det * ∏ a, B j (f a) a) = _
    rw [← det_rect]
    by_cases h : i = j
    · subst j
      simp [diag]
    · simp [h,offdiag i j h]
  calc
    Fintype.card I = (X * Y).rank := by rw [xy, Matrix.rank_one]
    _ ≤ X.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (D → U) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_fun

end PaperII.Families
