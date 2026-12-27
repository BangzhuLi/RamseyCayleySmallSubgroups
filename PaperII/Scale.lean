module

public import Ramsey.Transfer

@[expose] public section

/-!
# Uniform scales for the linear bound

All logarithms in this module are integer base-two logarithms. The constants
in the exponent budget will be chosen independently of the clique size
multiplier. The degree threshold may depend on that multiplier.
-/

namespace Ramsey.Scales
open Ramsey.Transfer
set_option autoImplicit false

/-- A slightly padded bit width, fixed before choosing any sample. -/
def tau (n : ℕ) : ℕ := Nat.log 2 n + 2

theorem lt_pow_tau (n : ℕ) : n < 2 ^ tau n := by
  exact Nat.lt_pow_of_log_lt (by decide) (by unfold tau; omega)

private theorem square_le_exp (x : ℕ) (h : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ 2 x]
    nlinarith

/-- A finite proof that powers of log are eventually dominated by the
argument. This also works for exponents too large for numerical expansion. -/
theorem polylog {K D : ℕ} :
    ∃ N : ℕ, ∀ x ≥ N, K * (tau x) ^ D ≤ x := by
  let A := K + 3 * D + 4
  refine ⟨2 ^ (2 ^ A), ?_⟩
  intro x hx
  let l := Nat.log 2 x
  let u := Nat.log 2 l
  have hl : 2 ^ A ≤ l := Nat.le_log_of_pow_le (by decide) hx
  have hu : A ≤ u := Nat.le_log_of_pow_le (by decide) hl
  have h4 : 4 ≤ u := by unfold A at hu; omega
  have hlu : u^2 ≤ l :=
    (square_le_exp u h4).trans (Nat.pow_log_le_self _ (by
      have : 0 < 2 ^ A := Nat.pow_pos (by decide)
      omega))
  have hcost : K + (u+2)*D ≤ l := by
    have hd : (K+3*D+4)*u ≤ u*u := Nat.mul_le_mul_right _ hu
    have hh : K+2*D ≤ (K+2*D)*u := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hwidth : tau x ≤ 2 ^ (u+2) := by
    have hlt : l < 2 ^ (u+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hp : 1 ≤ 2 ^ (u+1) := Nat.pow_pos (by decide)
    change l + 2 ≤ 2 ^ (u+1+1)
    rw [pow_succ]
    omega
  calc
    _ ≤ 2 ^ K * (2 ^ (u+2)) ^ D :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hwidth _)
    _ = 2 ^ (K + (u+2)*D) := by rw [pow_add 2 K, pow_mul]
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hcost
    _ ≤ x := Nat.pow_log_le_self _ (by
      have : 0 < 2 ^ (2^A) := Nat.pow_pos (by decide)
      omega)

theorem polylog_linear (K D : ℕ) :
    ∃ R : ℕ, ∀ j ≥ 1, K * (tau j)^D ≤ R*j := by
  obtain ⟨N,h⟩ := polylog (K := K) (D := D)
  refine ⟨K * (tau N)^D + 1, ?_⟩
  intro j hj
  by_cases hn : N ≤ j
  · exact (h _ hn).trans (Nat.le_mul_of_pos_left j (by omega))
  have he : tau j ≤ tau N :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega : j ≤ N)) _
  have hh := Nat.mul_le_mul_left K (Nat.pow_le_pow_left he D)
  exact hh.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hj))

def tlog (n : ℕ) := Nat.log 2 n

theorem log_upper (n : ℕ) : tlog n ≤ 2 * tau n := by unfold tlog tau; omega

def bandLog (c d n : ℕ) := (c+6) * (256 * tau (tau n))^(d+1)

theorem bandLog_quartic (c d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (bandLog c d n)^4 ≤ tau n := by
  obtain ⟨N,hN⟩ := polylog (K := ((c+6)*256^(d+1))^4) (D := (d+1)*4)
  refine ⟨2^N, fun n hn => ?_⟩
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hh := hN (tau n) (by unfold tau; omega)
  unfold bandLog
  rw [mul_pow 256, ← mul_assoc, mul_pow, ← pow_mul]
  exact hh

theorem bandLog_large (c d n : ℕ) :
    6 * (256 * tau (tau n)) + c * (256 * tau (tau n)) ^ d ≤ bandLog c d n := by
  let b := 256 * tau (tau n)
  have hb : 1 ≤ b := by unfold b tau; omega
  have h1 : 1 ≤ b^d := Nat.pow_pos hb
  have h2 : b^d ≤ b^(d+1) := Nat.pow_le_pow_right hb (by omega)
  have h3 : b ≤ b^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left b h1
  unfold bandLog
  rw [Nat.add_mul, Nat.add_comm (c * _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left 6 h3) (Nat.mul_le_mul_left c h2)

theorem bandLog_width (c d n : ℕ) : 6 ≤ bandLog c d n := by
  have h := bandLog_large c d n
  have ht : 1 ≤ tau (tau n) := by unfold tau; omega
  omega

theorem bandLog_small {c d n : ℕ} (hq : (bandLog c d n)^4 ≤ tau n) :
    (2 ^ (bandLog c d n))^100 ≤ n ∧ 100 * bandLog c d n ≤ tau n := by
  let r := bandLog c d n
  have hr : 6 ≤ r := bandLog_width c d n
  have hc : 102 * r ≤ tau n := by
    have h : 102 ≤ r ^ 3 := (show 102 ≤ (6:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hr 3)
    exact (Nat.mul_le_mul_right r h).trans ((pow_succ r 3).symm.le.trans hq)
  have h' : r * 100 ≤ Nat.log 2 n := by unfold tau at hc; omega
  constructor
  · rw [← pow_mul]
    exact Nat.pow_le_of_le_log (by
      intro hz
      rw [hz, Nat.log_zero_right] at h'
      omega) h'
  · change 100 * r ≤ _
    omega

theorem bandLog_rows {c d n j mult : ℕ} (hj : j ≤ 128 * tlog n)
    (hmult : mult ≤ 2 ^ (c * tau j ^ d)) :
    tau n ≤ 2^bandLog c d n ∧ j ≤ 2^bandLog c d n ∧
    4*j^3*mult ≤ 2^bandLog c d n := by
  let b := 256 * tau (tau n)
  have ht : 1 ≤ tau (tau n) := by unfold tau; omega
  have hjt : tau j ≤ b := by
    have ho : j ≤ 2^(8 + tau (tau n)) := by
      calc
        _ ≤ 128 * (2 * tau n) := hj.trans (Nat.mul_le_mul_left _ (log_upper n))
        _ = 2^8 * tau n := by ring
        _ ≤ 2^8 * 2^tau (tau n) := Nat.mul_le_mul_left _ (lt_pow_tau _).le
        _ = _ := (pow_add _ _ _).symm
    have hlog := Nat.log_mono_right (b := 2) ho
    rw [Nat.log_pow (by decide)] at hlog
    change Nat.log 2 j + 2 ≤ 256 * tau (tau n)
    omega
  have hlarge : 6 * b + c * b ^ d ≤ bandLog c d n := bandLog_large c d n
  have hb : 2 ≤ b := by unfold b; omega
  have hsmall : tau (tau n) ≤ bandLog c d n := by unfold b at hlarge; omega
  have hj' : tau j ≤ bandLog c d n := by omega
  refine ⟨(lt_pow_tau _).le.trans (Nat.pow_le_pow_right (by decide) hsmall),
    (lt_pow_tau _).le.trans (Nat.pow_le_pow_right (by decide) hj'), ?_⟩
  have hcost : 2 + tau j * 3 + c * tau j ^ d ≤ bandLog c d n := by
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hjt d)
    omega
  calc
    _ ≤ 2 ^ 2 * (2 ^ tau j)^3 * 2 ^ (c * tau j ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (lt_pow_tau j).le _)) hmult
    _ = 2 ^ (2 + tau j * 3 + c * tau j ^ d) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcost

def guptaU (K : ℕ) := max (2^32) (Nat.clog 2 (max 2 K))

theorem guptaU_le (j : ℕ) : guptaU (129 * j^10) ≤ 2^32 * tau j := by
  have ht : 2 ≤ tau j := by unfold tau; omega
  apply max_le
  · exact Nat.le_mul_of_pos_right _ (by omega)
  apply Nat.clog_le_of_le_pow
  apply max_le
  · exact (show 2 ≤ (2:ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^8 * (2 ^ tau j)^10 := Nat.mul_le_mul
      (by decide) (Nat.pow_le_pow_left (lt_pow_tau _).le _)
    _ = 2^(8+tau j*10) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem gupta_power {a b j : ℕ} (hab : a ≤ b) :
    guptaU (129*j^10) ^ a ≤ (2^32)^b * (tau j)^b := by
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (guptaU_le j) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (by decide))
      (by unfold tau; omega)) hab)

end Ramsey.Scales
