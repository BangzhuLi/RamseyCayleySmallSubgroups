module

public import PaperII.Power.BudgetScale

@[expose] public section

/-! Integer estimates. The elementary double-log argument for polylog is
adapted from R01 B03 PaperII/Scale, with a one-bit width. -/
namespace PaperII.Power.Coding

theorem polylog (K D : ℕ) : ∃ M : ℕ, ∀ n ≥ M, K * width n ^ D ≤ n := by
  have sq (x : ℕ) (h : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
    induction x, h using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [pow_succ 2 x]; nlinarith
  let A := K + 2 * D + 4
  refine ⟨2 ^ (2 ^ A), fun n hn => ?_⟩
  let l := Nat.log 2 n
  let t := Nat.log 2 l
  have hl : 2 ^ A ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have ht : A ≤ t := Nat.le_log_of_pow_le (by decide) hl
  have hp : 0 < l := lt_of_lt_of_le (Nat.two_pow_pos _) hl
  have tt : t^2 ≤ l := (sq t (by unfold A at ht; omega)).trans (Nat.pow_log_le_self _ hp.ne')
  have cost : K+(t+1)*D ≤ l := by
    have e : (K+2*D+4)*t ≤ t*t := Nat.mul_le_mul_right _ ht
    have f : K+D ≤ (K+D)*t := Nat.le_mul_of_pos_right _ (by unfold A at ht; omega)
    nlinarith only [tt,e,f]
  have hw : width n ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) l
  calc
    _ ≤ 2 ^ K * (2 ^ (t+1)) ^ D :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hw _)
    _ = 2 ^ (K + (t+1)*D) := by rw [pow_add 2 K, pow_mul]
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) cost
    _ ≤ n := Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hn))

lemma width_mul (x y : ℕ) : width (x*y) ≤ (x+1) * width y := by
  have h : x*y < 2^(x+width y) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left x (wexp y)).trans_lt
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _))
  by_cases h0 : x*y = 0
  · rw [h0]; exact one_le_mul_of_one_le_of_one_le (Nat.succ_pos _) (wp y)
  have t := Nat.log_lt_of_lt_pow (by omega : x*y ≠ 0) h
  have e := Nat.le_mul_of_pos_right x (wp y)
  unfold width
  rw [add_mul,one_mul]
  unfold width at e t
  omega

/-- Uniform over all layers below the chosen cutoff. -/
theorem pieces (K a d : ℕ) : ∃ M : ℕ, ∀ n ≥ M, ∀ j ≤ boundary K n,
    pieceLimit a d j ≤ n.sqrt := by
  obtain ⟨T,hT⟩ := polylog (4*a*(K+1)^d) d
  refine ⟨2^(T+1), fun n hn j hj => ?_⟩
  have hl : T+1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have e := hT (width n) (by unfold width; omega)
  have b : width j ≤ (K+1)*width (width n) :=
    (Nat.add_le_add_right (Nat.log_mono_right hj) 1).trans (width_mul _ _)
  have r : 4*a*width j^d ≤ width n := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b d)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact e
  apply Nat.le_sqrt.mpr
  unfold pieceLimit
  rw [← pow_add]
  apply le_trans _ (Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) hn)))
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc] at r
  unfold width at r ⊢
  omega

def short (n : ℕ) := n.sqrt + 1
lemma short_ok {n : ℕ} (hn : 2 ≤ n) :
    0 < short n ∧ short n ≤ n ∧ n ≤ short n * short n := by
  have h : n.sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  exact ⟨Nat.succ_pos _,h,(Nat.lt_succ_sqrt n).le⟩

lemma small_width (D : ℕ) : ∃ M : ℕ, ∀ n ≥ M, D * width n ≤ n.sqrt := by
  obtain ⟨M,h⟩ := polylog (D^2) 2
  refine ⟨M,fun n hn => Nat.le_sqrt.mpr ?_⟩
  rw [← pow_two, mul_pow]
  exact h n hn

lemma short_cost (D : ℕ) : ∃ M : ℕ, ∀ n ≥ M, D * short n * width n ≤ n := by
  obtain ⟨M,h⟩ := small_width (2*D)
  refine ⟨M+1,fun n hn => ?_⟩
  have p : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  calc
    _ ≤ D*(2*n.sqrt)*width n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold short; omega))
    _ = 2*D*width n*n.sqrt := by ring
    _ ≤ n.sqrt*n.sqrt := Nat.mul_le_mul_right _ (h n (by omega))
    _ ≤ n := Nat.sqrt_le _

theorem pad_eventually (A K a d : ℕ) : ∃ M : ℕ, ∀ n ≥ M, ∀ j ≤ boundary K n,
    32*(A*(1+pieceLimit a d j+j)*width n) ≤ n := by
  obtain ⟨M,h⟩ := pieces K a d
  obtain ⟨R,r⟩ := small_width K
  obtain ⟨T,t⟩ := short_cost (64*A)
  refine ⟨M+R+T,fun n hn j hj => ?_⟩
  have b : 1+pieceLimit a d j+j ≤ 2*short n := by
    have e := h n (by omega) j hj
    have f := hj.trans (r n (by omega))
    unfold short
    omega
  refine (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A b))).trans ?_
  exact (le_of_eq (by ring : 32*(A*(2*short n)*width n) = 64*A*short n*width n)).trans
    (t n (by omega))

end PaperII.Power.Coding
