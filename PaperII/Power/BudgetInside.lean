module

public import PaperII.Power.BudgetGrowth

@[expose] public section

namespace PaperII.Power.Coding

variable {n j m A z N v : ℕ}

/-- Two recoveries after one seed. -/
def deg (A : ℕ) := 4*A+9
lemma cap (hz : z ≤ n^A) (hj : j ≤ n) :
    capSize z j ≤ 2 ^ (deg A * width n) := by
  let w := width n
  have h : z ≤ 2 ^ (w*A) := hz.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (wexp n) _)
  have g : j ≤ 2 ^ w := hj.trans (wexp n)
  have r : outer z j ≤ 2 ^ ((2*A+4)*w) := by
    have e : 8 ≤ 2 ^ (3*w) := (show 8 ≤ 2 ^ (3*1) by decide).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (wp _)))
    refine (Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul e g)).trans ?_
    simp only [← pow_add]
    exact le_of_eq (by ring)
  apply max_le
  · exact r.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by unfold deg; omega)))
  · refine (Nat.mul_le_mul (Nat.mul_le_mul r r) g).trans ?_
    simp only [← pow_add]
    unfold deg w
    exact le_of_eq (by ring)

lemma expense_le (hN : 1 ≤ N) (j : ℕ) :
    expense N j ≤ 2^(1 + width N * (9*j)) := by
  have h (k : ℕ) : listCost N k ≤ 2 ^ (width N*k) := by
    unfold listCost
    rw [pow_mul]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_right hN (min_le_left _ _)).trans
      (Nat.pow_le_pow_left (wexp _) k))
  refine (Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul (h (8*j)) (h j))).trans ?_
  rw [← pow_add, pow_add 2 1, pow_one]
  exact le_of_eq (by ring)

lemma fee_le {t : ℕ} (h : m ≤ 2 ^ t) (v : ℕ) : feeBound m v ≤ 2^(2*t*v) := by
  unfold feeBound
  refine (Nat.pow_le_pow_left ((Nat.choose_le_pow m v).trans (Nat.pow_le_pow_left h v)) 2).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact le_of_eq (by ring)

/-- Bound the final enumeration by (32j)^n using the central binomial
coefficient. No asymptotic Stirling estimate is needed. -/
lemma choose_linear (n j : ℕ) : (8*j*n).choose n ≤ 2^((5 + width j)*n) := by
  have e : n^n ≤ n.factorial * 2^(2*n) := by
    calc
      _ ≤ (2*n+1-n)^n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*n).descFactorial n := Nat.pow_sub_le_descFactorial _ _
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.descFactorial_le_pow ..).trans ?_
  rw [mul_pow]
  have h : 8*j ≤ 2^(3+width j) := by rw [pow_add]; exact Nat.mul_le_mul_left 8 (wexp j)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h n) e).trans ?_
  rw [← pow_mul,mul_left_comm,← pow_add]
  exact le_of_eq (by ring)

def thinBits (D j n : ℕ) := D*n + 16*D*j*width n^3

lemma thin {D : ℕ} (h : m ≤ 2 ^ (D*width n)) (hn : 0<n) (hj : 0<j) :
    countThin (standard hn hj) m ≤ 2 ^ thinBits D j n := by
  change m.choose (n/width n) * (m*m)^(4*j*width n*(2*width n)) ≤ _
  have a : m.choose (n/width n) ≤ 2^(D*n) := by
    refine (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left h _).trans ?_)
    rw [← pow_mul,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
  refine (Nat.mul_le_mul a (Nat.pow_le_pow_left (Nat.mul_le_mul h h) _)).trans ?_
  rw [← pow_add,← pow_mul,← pow_add]
  unfold thinBits
  exact le_of_eq (by ring)

def refinement (D j n : ℕ) := 2 * thinBits D j n + 2*(5+width j)*n

lemma refine_le {D : ℕ} (h : m ≤ 2 ^ (D*width n)) (hn : 0<n) (hj : 0<j) :
    countThin (standard hn hj) m ^ 2 * feeBound (standard hn hj).a n ≤
    2 ^ refinement D j n := by
  change _ * ((8*j*n).choose n)^2 ≤ _
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (thin h hn hj) 2)
    (Nat.pow_le_pow_left (choose_linear n j) 2)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add]
  unfold refinement
  exact le_of_eq (by ring)

/-- The n/width n origins cost D n bits per side. Choose u before C. -/
theorem choose_u (D : ℕ) : ∃ u : ℕ, 0<u ∧ ∀ j ≥ u, 32*(2*D+2*(5+width j)) ≤ j := by
  obtain ⟨R,h⟩ := polylog (32*(2*D+12)) 1
  refine ⟨R+1,Nat.succ_pos _,fun j hj => ?_⟩
  have e := h j (by omega)
  rw [pow_one] at e
  have f := Nat.le_mul_of_pos_right (2*D+10) (wp j)
  rw [show 2*D+12 = 2*D+10+2 by omega, mul_assoc,add_mul] at e
  omega

theorem refinement_le {D : ℕ}
    (hj : 32*(2*D+2*(5+width j)) ≤ j)
    (hn : 1024*D*width n^3 ≤ n) :
    16 * refinement D j n ≤ j*n := by
  have a := Nat.mul_le_mul_right n hj
  have b := Nat.mul_le_mul_left j hn
  unfold refinement thinBits
  nlinarith only [a,b]

end PaperII.Power.Coding
