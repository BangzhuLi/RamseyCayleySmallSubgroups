module

public import PaperII.Power.BudgetInside

@[expose] public section

/-! Separate the subgroup index, the geometric seed table, the two centre
lists and the one orientation bit. -/
noncomputable section
namespace PaperII.Power.Coding
universe v

variable {G : Type v} [Group G] [Fintype G]
variable {N σ n c j b A B a d l : ℕ}

def rate (A B b : ℕ) := 100 + A + 2*B + b
def mainBits (A B b c j S : ℕ) := rate A B b * width c * j * S
def pad (A a d n j : ℕ) := A * (1+pieceLimit a d j+j)*width n

lemma main_le (A B b c N σ : ℕ) (hj : 1 ≤ j) :
    width σ + width N * (2*(bits N σ c j+1)+b*j) + width N*(A*j) +
      (1 + width N*(9*j)) ≤ mainBits A B b c j (units N σ) := by
  let W := width N
  let S := units N σ
  let T := width c*j*S
  have hw : W ≤ S := Nat.le_add_right _ _
  have hs : S ≤ T := Nat.le_mul_of_pos_left _ (Nat.mul_pos (wp _) hj)
  have x : width σ ≤ T := (Nat.le_add_left _ _).trans hs
  have y : W ≤ T := hw.trans hs
  have z : 1 ≤ T := (wp N).trans y
  have w : W*(S/W) ≤ T := (Nat.mul_div_le S W).trans hs
  have v : W*width c ≤ T := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hj) hw
  have f : W*j ≤ T := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (wp c)) hw
  have r : 1 + width σ + 22*W + 2*(W*width c) + 2*(W*(S/W)) +
      (69+A+b)*(W*j) ≤ (100+A+2*B+b)*T := by
    have hb : 0 ≤ B*T := Nat.zero_le _
    nlinarith only [x,y,z,w,v,Nat.mul_le_mul_left (69+A+b) f,hb]
  unfold mainBits rate bits
  unfold T W S at r
  exact (le_of_eq (by ring : _ = 1 + width σ + 22*width N + 2*(width N*width c) +
    2*(width N*(units N σ/width N)) + (69+A+b)*(width N*j))).trans
    (r.trans (le_of_eq (by ring)))

lemma small_table (B b c : ℕ) (hg : 2 ≤ Fintype.card G) (hj : 1 ≤ j)
    (hl : l ≤ smallLimit (Fintype.card G) n A a d j) :
    recordCount G (bits (Fintype.card G) (sigma G) c j) b j * l * expense (Fintype.card G) j ≤
      2^(mainBits A B b c j (units (Fintype.card G) (sigma G)) + pad A a d n j) := by
  let N := Fintype.card G
  let k := bits N (sigma G) c j
  have hr : recordCount G k b j ≤ 2^(width (sigma G) + width N*(2*(k+1)+b*j)) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (wexp (sigma G)) (Nat.pow_le_pow_left (wexp N) _)
  have h : l ≤ 2^(width N*(A*j)+pad A a d n j) := by
    rw [pow_add,pow_mul]
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (wexp N) _))
  refine (Nat.mul_le_mul (Nat.mul_le_mul hr h) (expense_le (by omega : 1 ≤ Fintype.card G) j)).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact (le_of_eq (by ring : _ = width (sigma G) + width N * (2*(k+1)+b*j) + width N*(A*j)
    + (1+width N*(9*j)) + pad A a d n j)).trans
      (Nat.add_le_add_right (main_le A B b c N (sigma G) hj) _)

lemma large_table (A b c σ : ℕ) (hn : 1 ≤ N) (hj : 1 ≤ j) (hw : width n ≤ j)
    (hl : l ≤ largeLimit N n B j) :
    l * expense N j ≤ 2^(mainBits A B b c j (units N σ) + B*n*width n) := by
  have h : l ≤ 2^(width N*(B*(j+width n))+B*n*width n) := by
    rw [pow_add,pow_mul]
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (wexp N) _))
  refine (Nat.mul_le_mul h (expense_le hn j)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let T := width c*j*units N σ
  have x : width N*j ≤ T := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (wp c)) (Nat.le_add_right _ _)
  have y : 1 ≤ T := (Nat.mul_pos (wp N) hj).trans_le x
  have z := Nat.mul_le_mul_left (width N*B) hw
  have q : width N*(B*(j+width n)) + (1 + width N*(9*j)) ≤ (100+A+2*B+b)*T := by
    nlinarith only [y,z,Nat.mul_le_mul_left (2*B+9) x, Nat.zero_le (A*T), Nat.zero_le (b*T)]
  unfold mainBits rate
  unfold T at q
  linarith only [q]

theorem choose_c (A B b u : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ c ≥ R, 192*u*rate A B b*width c ≤ c := by
  obtain ⟨M,h⟩ := polylog (192*u*rate A B b) 1
  exact ⟨M+1,Nat.succ_pos _,fun c hc => by simpa only [pow_one] using h c (by omega)⟩

theorem group_cost {u : ℕ} (hu : 1 ≤ u) (hc : 192*u*rate A B b*width c ≤ c)
    (s : Scaled N σ n c) (j : ℕ) :
    32*mainBits A B b c j (units N σ) ≤ (if j < u then 1 else j)*n := by
  have e := (Nat.mul_le_mul_right (units N σ) hc).trans s.lower
  have t : 32*mainBits A B b c u (units N σ) ≤ n := by
    unfold mainBits
    linarith only [e]
  split
  next lt =>
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lt.le))).trans t
  next =>
    have f : 32*mainBits A B b c 1 (units N σ) ≤ n :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))).trans t
    unfold mainBits at *
    linarith only [Nat.mul_le_mul_left j f]

end PaperII.Power.Coding
