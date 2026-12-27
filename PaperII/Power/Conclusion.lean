module

public import PaperII.Power.Demand

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
universe v

def L (G : Type v) [Fintype G] := Real.logb 2 (Fintype.card G)

abbrev Small (G : Type v) [Group G] [Fintype G] (p : ℕ) :=
  {P : Subgroup G // (Nat.card P : ℝ) ≤ L G ∧ ∃ a : ℕ, Nat.card P = p^a}

def s (G : Type v) [Group G] [Fintype G] (p : ℕ) := Nat.card (Small G p)
def scale (G : Type v) [Group G] [Fintype G] :=
  L G + Real.logb 2 ((s G 2 * s G 3 : ℕ) : ℝ)

variable {G : Type v} [Group G] [Fintype G]

omit [Group G] in
lemma one_le_L (h : 2 ≤ Fintype.card G) : 1 ≤ L G := by
  have e : (2:ℝ) ≤ Fintype.card G := by exact_mod_cast h
  unfold L
  simpa only [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using
    Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2) e

instance smallFinite (p : ℕ) : Finite (Small G p) := by
  let _ : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  exact Subtype.finite

lemma count_pos (p : ℕ) (h : 2 ≤ Fintype.card G) : 0 < s G p := by
  let _ : Nonempty (Small G p) := ⟨⟨⊥, by simpa using one_le_L h, 0, by simp⟩⟩
  exact Nat.card_pos

lemma one_le_scale (h : 2 ≤ Fintype.card G) : 1 ≤ scale G := by
  have l : (1:ℝ) ≤ ((s G 2 * s G 3 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (count_pos 2 h) (count_pos 3 h))
  exact (one_le_L h).trans (le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) l))

lemma exponential (k : ℕ) (hk : 16 ≤ k) : 32*(k+1) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma error_lt_one {n u : ℕ} (hn : 128 ≤ n) (hu : 0 < u) (hun : u ≤ n) :
    error u n < 1 := by
  have hn' : 4*n < 2^(n/8) := by
    have := exponential (n/8) (by omega)
    omega
  have hn'' : 4*(n:ℝ) < 2^((n : ℝ)/8) := by
    have e : ((n/8 : ℕ) : ℝ)*8 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 8
    apply lt_of_lt_of_le _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show ((n/8 : ℕ) : ℝ) ≤ (n:ℝ)/8 by linarith))
    rw [Real.rpow_natCast]
    exact_mod_cast hn'
  have pr : 0 ≤ rate n := by unfold rate; positivity
  have hcard : ((Icc u n).card : ℝ) ≤ n := by
    exact_mod_cast (show (Icc u n).card ≤ n by rw [Nat.card_Icc]; omega)
  have ub : (u:ℝ) ≤ n := by exact_mod_cast hun
  have hsum : (∑ j ∈ Icc u n, rate (j*n)) ≤ (n:ℝ)*rate n := by
    calc
      _ ≤ ∑ _j ∈ Icc u n, rate n := by
        apply sum_le_sum
        intro j hj
        have e : n ≤ j*n := Nat.le_mul_of_pos_left n (hu.trans_le (mem_Icc.mp hj).1)
        have e' : (n:ℝ) ≤ ((j*n : ℕ) : ℝ) := by exact_mod_cast e
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard pr
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right ub pr) hsum)
  rw [← add_mul,rate,Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one,
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

def Catalogues : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → Nonempty (Catalogue G ⌈C*scale G⌉₊ u)

def SimultaneousPrescriptions : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → ∀ M : Matching G,
      let n := ⌈C * scale G⌉₊
      ((failSet M n).card : ℝ) / Fintype.card (Bits M) ≤ error u n

def TwoPrimes : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∃ c : G → Bool, Symm c ∧ (maximum c : ℝ) ≤ K * scale G

theorem simultaneous_prescriptions_of_catalogues (a : Catalogues.{v}) :
    SimultaneousPrescriptions.{v} := by
  obtain ⟨C₀,hC,u,hu,h⟩ := a
  refine ⟨C₀,hC,u,hu,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro G _ _ hG hs M
  have hp : 0 < C * scale G := mul_pos (by linarith) (by linarith [one_le_scale hG])
  obtain ⟨D⟩ := hN G hG hs
  exact from_catalogue M (Nat.ceil_pos.mpr hp) hu D

theorem two_primes_of_simultaneous (a : SimultaneousPrescriptions.{v}) : TwoPrimes.{v} := by
  obtain ⟨C₀,hC,u,hu,h⟩ := a
  let C := C₀ + (u:ℝ) + 128
  have uc : 0 ≤ (u:ℝ) := by positivity
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨N,hN⟩ := h C (by unfold C; linarith)
  let K : ℝ := (N:ℝ) + 2*(C+1)
  have nk : (N:ℝ) ≤ K := by unfold K; linarith
  have ck : 2*(C+1) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) N]
  have kp : 0 < K := by linarith
  refine ⟨K,kp,?_⟩
  intro G _ _ hg
  have sc := one_le_scale hg
  by_cases hn : N ≤ Fintype.card G
  · let n := ⌈C * scale G⌉₊
    have cn : C ≤ (n : ℝ) := (le_mul_of_one_le_right cp.le sc).trans (Nat.le_ceil _)
    have un : u ≤ n := by exact_mod_cast (show (u:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    have ln : 128 ≤ n := by exact_mod_cast (show (128:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    obtain ⟨M⟩ := matching_exists G
    have strict : ((failSet M n).card : ℝ) / Fintype.card (Bits M) < 1 :=
      (hN G hg hn M).trans_lt (error_lt_one ln hu un)
    have good : ∃ w : Bits M, Successful n (colour M w) := by
      by_contra! he
      have e : failSet M n = univ := by ext w; simp [failSet,he w]
      rw [e,card_univ,div_self (by exact_mod_cast (Fintype.card_pos (α := Bits M)).ne')] at strict
      exact lt_irrefl _ strict
    obtain ⟨w,hw⟩ := good
    refine ⟨colour M w,symmetric M w,?_⟩
    have en : (n:ℝ) < C * scale G + 1 := Nat.ceil_lt_add_one (mul_nonneg cp.le (by linarith))
    have m : (maximum (colour M w) : ℝ) < 2*(n:ℝ) := by exact_mod_cast hw.1
    nlinarith only [m,en,sc,mul_le_mul_of_nonneg_right ck (by linarith : 0 ≤ scale G)]
  · refine ⟨fun _ => false,fun _ => rfl,?_⟩
    have t : maximum (fun _ : G => false) ≤ Fintype.card G :=
      maximumOn_le_iff.mpr (fun A _ _ => card_le_univ A)
    have tt : (maximum (fun _ : G => false) : ℝ) ≤ N :=
      by exact_mod_cast t.trans (le_of_not_ge hn)
    exact tt.trans (nk.trans (le_mul_of_one_le_right kp.le sc))

theorem two_primes_of_catalogues (h : Catalogues.{v}) : TwoPrimes.{v} :=
  two_primes_of_simultaneous (simultaneous_prescriptions_of_catalogues h)

end PaperII.Power
