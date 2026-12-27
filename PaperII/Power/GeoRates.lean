module

public import PaperII.Power.SmallTable

@[expose] public section

noncomputable section
open Finset Ramsey.Scales
namespace PaperII.Power.Geo

theorem u_bound (j : ℕ) : guptaU (129*(j^2)^10) ≤ (2^32*4)*width j := by
  have h : j^2 ≤ 2^(width j*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le _
  have hh := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hh
  rw [mul_assoc]
  exact (guptaU_le (j^2)).trans (Nat.mul_le_mul_left _ (by unfold tau; unfold width at *; omega))

theorem rates (e d : ℕ) (he : e ≤ d) (hd : 1 ≤ d) :
    ∃ a R : ℕ, ∀ j ≥ 1,
      guptaU (129*(j^2)^10)^e ≤ R*j ∧
      a*width j^d ≤ R*j ∧
      4*(j^2)^3*2^(guptaU (129*(j^2)^10)^d) ≤ pieceLimit a d j := by
  let c : ℕ := 2^32*4
  let a := c^d+8
  obtain ⟨R,h⟩ := polylog_linear a d
  refine ⟨a,R,fun j hj => ?_⟩
  have hw : width j ≤ width j^d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < width j from Nat.succ_pos _) hd
  have hlin : a*width j^d ≤ R*j :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show width j ≤ tau j by
      unfold width tau; omega) _)).trans (h j hj)
  let u := guptaU (129*(j^2)^10)
  have hu : u^d ≤ c^d * width j^d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (u_bound j) d
  have hu' : 0 < u := lt_of_lt_of_le (Nat.two_pow_pos 32) (le_max_left _ _)
  refine ⟨(Nat.pow_le_pow_right hu' he).trans (hu.trans ((Nat.mul_le_mul_right _
    (show c^d ≤ a by unfold a; omega)).trans hlin)),hlin,?_⟩
  have hbits : 2+width j*6+u^d ≤ a*width j^d := by
    have hw' : 1 ≤ width j := Nat.succ_pos _
    unfold a
    rw [add_mul]
    omega
  calc
    _ = 2^2*j^6*2^(u^d) := by rw [← pow_mul]; rfl
    _ ≤ 2^2*(2^width j)^6*2^(u^d) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le _))
    _ = 2^(2+width j*6+u^d) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

end PaperII.Power.Geo
