module

public import PaperII.Power.BudgetInterface
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! A discrete scale keeps all coding estimates in ℕ. The only conversions to
ℝ are at the input scale, the subgroup cutoff and the final price. -/
noncomputable section
namespace PaperII.Power.Coding
universe v

lemma wp (x : ℕ) : 1 ≤ width x := Nat.succ_pos _
lemma wexp (x : ℕ) : x ≤ 2 ^ width x := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le

lemma wr (x : ℕ) : (width x : ℝ) ≤ Real.logb 2 x + 1 := by
  unfold width
  push_cast
  exact add_le_add (Real.natLog_le_logb x 2) le_rfl
lemma rwid {x : ℕ} (hx : 0 < x) : Real.logb 2 x ≤ (width x : ℝ) := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast wexp x

def units (N σ : ℕ) := width N + width σ
def bits (N σ c j : ℕ) := 10 + width c + units N σ / width N + 30*j

structure Scaled (N σ n c : ℕ) : Prop where
  Npos : 2 ≤ N
  cpos : 1 ≤ c
  lower : c * units N σ ≤ 6*n
  upper : n ≤ 2*c * units N σ

variable {G : Type v} [Group G] [Fintype G]
def sigma (G : Type v) [Group G] [Fintype G] := s G 2 * s G 3

theorem scaled (hg : 2 ≤ Fintype.card G) {C : ℝ} (hc : 1 ≤ C) :
    Scaled (Fintype.card G) (sigma G) ⌈C*scale G⌉₊ ⌈C⌉₊ := by
  have h := one_le_scale hg
  have hs : 0 < sigma G := Nat.mul_pos (count_pos 2 hg) (count_pos 3 hg)
  have a : (units (Fintype.card G) (sigma G) : ℝ) ≤ 3 * scale G := by
    unfold units
    rw [Nat.cast_add]
    have b := wr (Fintype.card G)
    have d := wr (sigma G)
    change 1 ≤ Real.logb 2 (Fintype.card G) + Real.logb 2 (sigma G) at h
    change _ ≤ 3 * (Real.logb 2 (Fintype.card G) + Real.logb 2 (sigma G))
    linarith
  have b : scale G ≤ (units (Fintype.card G) (sigma G) : ℝ) := by
    unfold units
    rw [Nat.cast_add]
    exact add_le_add (rwid (by omega : 0 < Fintype.card G)) (rwid hs)
  have d : (⌈C⌉₊ : ℝ) ≤ 2*C := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ C)]
  have t : 1 ≤ C*scale G := one_le_mul_of_one_le_of_one_le hc h
  refine ⟨hg,Nat.ceil_pos.mpr (by linarith),?_,?_⟩
  · have e := mul_le_mul d a (by positivity) (by linarith)
    have r : (⌈C⌉₊ : ℝ) * units (Fintype.card G) (sigma G) ≤ 6 * (⌈C*scale G⌉₊ : ℝ) := by
      linarith [Nat.le_ceil (C*scale G)]
    exact_mod_cast r
  · have e := mul_le_mul (Nat.le_ceil C) b (by linarith) (by positivity)
    have r : (⌈C*scale G⌉₊ : ℝ) ≤ 2 * (⌈C⌉₊ : ℝ) * units (Fintype.card G) (sigma G) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ C*scale G)]
    exact_mod_cast r

variable {N σ c n j : ℕ}
lemma units_le (N σ : ℕ) : units N σ ≤ 2 ^ (units N σ / width N) * width N := by
  have t := Nat.lt_div_mul_add (a := units N σ) (wp N)
  exact t.le.trans (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

theorem fits (s : Scaled (Fintype.card G) (sigma G) n c) (j : ℕ) :
    ((256*n*j^30 : ℕ) : ℝ) ≤ 2 ^ (bits (Fintype.card G) (sigma G) c j) * L G := by
  let N := Fintype.card G
  let S := units N (sigma G)
  have e : 256*n*j^30 ≤ 2^(9 + width c + S / width N + 30*j) * width N := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (wexp c)) (units_le N (sigma G))
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (s.upper.trans t))
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)).le 30)).trans ?_
    change 256 * (2 * 2^width c * (2^(S / width N) * width N)) * (2^j)^30 ≤ _
    rw [pow_add,pow_add,pow_add,mul_comm 30 j,pow_mul]
    exact le_of_eq (by ring)
  have w : (width N : ℝ) ≤ 2 * L G := by
    have h : (width N : ℝ) ≤ L G + 1 := wr N
    linarith [one_le_L s.Npos]
  have e' : ((256*n*j^30 : ℕ) : ℝ) ≤ (2:ℝ)^(9 + width c + S / width N + 30*j) * width N := by
    exact_mod_cast e
  refine e'.trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_)
  rw [← mul_assoc,← pow_succ]
  have q : 9 + width c + S / width N + 30*j + 1 = bits N (sigma G) c j := by
    unfold bits S
    omega
  rw [q]

theorem pay {u j n x t : ℕ} (hx : x ≤ 2^t)
    (ht : 8*t ≤ (if j < u then 1 else j)*n) : (x : ℝ) ≤ price n u j := by
  unfold price
  have hr : (8:ℝ) * t ≤ (((if j < u then 1 else j)*n : ℕ) : ℝ) := by exact_mod_cast ht
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (t : ℝ) ≤ _ by linarith))
  rw [Real.rpow_natCast]
  exact_mod_cast hx

end PaperII.Power.Coding
