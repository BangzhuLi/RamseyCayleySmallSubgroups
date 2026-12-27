module

public import PaperII.Families.Transfer
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Matrix Finset
variable {H F D I : Type*} [Group H] [Field F] [Fintype D] [DecidableEq D]
    [Fintype I]

abbrev Act (H F D : Type*) [Group H] [Field F] [Fintype D] [DecidableEq D] :=
  H →* (Matrix D D F)ˣ

def intertwines (r s : Act H F D) (X : Matrix D D F) : Prop :=
  ∀ g, (r g).val * X = X * (s g).val

def average (P : Subgroup H) [Fintype (H ⧸ P)] (r s : Act H F D) : Matrix D D F :=
  (Fintype.card (H ⧸ P) : F)⁻¹ •
    ∑ u : H ⧸ P, (r u.out).val * (s u.out⁻¹).val

theorem average_id (P : Subgroup H) [Fintype (H ⧸ P)] (r : Act H F D)
    (h : (Fintype.card (H ⧸ P) : F) ≠ 0) : average P r r = 1 := by
  unfold average
  simp only [map_inv, Units.mul_inv, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ h]

theorem average_intertwines (P : Subgroup H) [Fintype (H ⧸ P)] (r s : Act H F D)
    (agree : ∀ p ∈ P, r p = s p) : intertwines r s (average P r s) := by
  intro g
  unfold average
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  let e : Equiv.Perm (H ⧸ P) := MulAction.toPerm g
  rw [← Equiv.sum_comp e (fun v : H ⧸ P =>
    (r v.out).val * (s v.out⁻¹).val * (s g).val)]
  refine Finset.sum_congr rfl fun u _ => ?_
  let c := (e u).out⁻¹ * (g * u.out)
  have hc : c ∈ P := by
    change (e u).out⁻¹ * (g * u.out) ∈ P
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact (MulAction.Quotient.mk_smul_out P g u).symm
  have h1 : g * u.out = (e u).out * c := by simp [c]
  have h2 : c * u.out⁻¹ = (e u).out⁻¹ * g := by simp [c,mul_assoc]
  rw [← mul_assoc, ← Units.val_mul, ← map_mul, h1, map_mul, agree _ hc,
      Units.val_mul, mul_assoc, ← Units.val_mul, ← map_mul, h2, map_mul,
      Units.val_mul, mul_assoc]

theorem fixed_restriction (P : Subgroup H) [Fintype (H ⧸ P)] (r : I → Act H F D)
    (hn : (Fintype.card (H ⧸ P) : F) ≠ 0)
    (agree : ∀ i j, ∀ p ∈ P, r i p = r j p)
    (sep : ∀ i j, i ≠ j → ∀ u : (Matrix D D F)ˣ, ¬ intertwines (r i) (r j) u.val) :
    Fintype.card I ≤ (Fintype.card (H ⧸ P) * Fintype.card D) ^ Fintype.card D := by
  classical
  let U := (H ⧸ P) × D
  let A (i : I) : Matrix D U F :=
    Matrix.of fun a x => (Fintype.card (H ⧸ P) : F)⁻¹ * (r i x.1.out).val a x.2
  let B (j : I) : Matrix U D F := Matrix.of fun x b => (r j x.1.out⁻¹).val x.2 b
  have fac (i j : I) : A i * B j = average P (r i) (r j) := by
    ext a b
    simp only [A, B, U, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, average,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [← Fintype.card_prod]
  apply det_separation A B
  · intro i
    rw [fac]
    exact average_id _ _ hn
  · intro i j hij
    rw [fac]
    by_contra h
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    apply sep i j hij hu.unit
    rw [hu.unit_spec]
    exact average_intertwines P _ _ (agree i j)
end PaperII.Families
