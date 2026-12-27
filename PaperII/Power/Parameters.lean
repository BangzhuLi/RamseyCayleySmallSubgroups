module

public import PaperII.Power.Inside

@[expose] public section

noncomputable section
namespace PaperII.Power

lemma bernoulli_nat (a v m : ℕ) :
    (a+m*v)*a^m ≤ a*(a+v)^m := by
  induction m with
  | zero => simp
  | succ m h =>
    calc
      _ ≤ (a+m*v)*a^m*(a+v) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (m*v*v*a^m)]
      _ ≤ a*(a+v)^m*(a+v) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [pow_succ,mul_assoc]

lemma decay {d v m : ℕ} (hd : 0 < d) (hv : v ≤ d) (hm : 2*d ≤ m*v) :
    2*(2*d-v)^m ≤ (2*d)^m := by
  let a := 2*d-v
  have ha : 0 < a := by unfold a; omega
  have e : a+v = 2*d := by unfold a; omega
  have b := bernoulli_nat a v m
  rw [e] at b
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : a*2 ≤ a+m*v)).trans b

lemma parameter_cost {d v m l n : ℕ} (hd : 0 < d) (hv : v ≤ d) (hm : 2*d ≤ m*v)
    (hen : n ≤ 2^l) (hr : l ≤ m*(2*l)) :
    (2*d-v)^(m*(2*l))*n ≤ d^(m*(2*l))*2^(m*(2*l)-l) := by
  have h := Nat.pow_le_pow_left (decay hd hv hm) (2*l)
  rw [mul_pow,← pow_mul,← pow_mul,mul_pow] at h
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<2) l)
  calc
    _ ≤ 2^l*((2*d-v)^(m*(2*l))*2^l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hen)
    _ = 2^(2*l)*(2*d-v)^(m*(2*l)) := by rw [two_mul l,pow_add]; ring
    _ ≤ _ := h
    _ = _ := by
      rw [mul_left_comm (2^l),← pow_add,Nat.add_sub_of_le hr,mul_comm]

def width (n : ℕ) := Nat.log 2 n + 1

def standard {n j : ℕ} (hn : 0<n) (hj : 0<j) : Process n (j*n) := by
  let l := width n
  have hl : 0 < l := Nat.succ_pos _
  have hln : l ≤ n := Nat.log_lt_self 2 hn.ne'
  let v := n / l
  let m := 4*j*l
  have hv : 0 < v := Nat.div_pos hln hl
  have vl : v*l ≤ n := Nat.div_mul_le_self _ _
  have vn : v ≤ n := Nat.div_le_self n l
  have vd := vn.trans (Nat.le_mul_of_pos_left n hj)
  have hm : 2*(j*n) ≤ m*v := by
    have low : n < v*l + l := by
      have h := Nat.mod_add_div n l
      have hb := Nat.mod_lt n hl
      unfold v
      rw [mul_comm (n/l)]
      omega
    have k : n ≤ 2*(v*l) := by have := Nat.le_mul_of_pos_left l hv; omega
    unfold m
    nlinarith only [Nat.mul_le_mul_left (2*j) k]
  have hr : l ≤ m*(2*l) :=
    (show l ≤ 2*l by omega).trans (Nat.le_mul_of_pos_left _ (by unfold m; positivity))
  refine ⟨v,m*(2*l),l,8*j*n,hv,vn,vd,hl,hr,parameter_cost
    (Nat.mul_pos hj hn) vd hm (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le hr,?_⟩
  unfold m
  nlinarith only [Nat.mul_le_mul_left (8*j*l) vl]

end PaperII.Power
