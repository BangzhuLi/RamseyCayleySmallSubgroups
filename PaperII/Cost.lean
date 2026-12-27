module

public import PaperII.Family
public import PaperII.Cutoff
public import PaperII.Bridge

@[expose] public section

namespace PaperII.IID
open Ramsey.Scales Ramsey.Words Ramsey.Gupta Finset
set_option autoImplicit false
set_option maxRecDepth 4096

def labelRate (R : ℕ) := 1+2*(400+1536*(12+R))
def rate (b R C : ℕ) := 2*b+2*(53+tau C)+5*R+2*labelRate R+21

theorem labels_le {j R s : ℕ} (hj : 1 ≤ j) (hs : s ≤ 4*j^3*2^(R*j)) :
    labelsCost j s ≤ labelRate R * j := by
  have hw : tau j ≤ 3*j := by
    have := Nat.log_le_self 2 j
    unfold tau
    omega
  have hb : s ≤ 2^(2+tau j*3+R*j) := by
    rw [pow_add,pow_add, pow_mul]
    exact hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (lt_pow_tau j).le _)))
  have hl := Nat.log_mono_right (b := 2) hb
  rw [Nat.log_pow (by decide)] at hl
  have ht : Nat.log 2 s + 1 ≤ (12+R)*j := by rw [add_mul]; omega
  unfold labelsCost labelRate
  rw [add_mul,one_mul,mul_assoc 2,add_mul,mul_assoc 1536]
  exact Nat.add_le_add hj (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _))

theorem cap_le (C : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ j ≤ 128*tlog n,
    256*j^15*(C*n) ≤ n^2 := by
  obtain ⟨N,h⟩ := polylog (K := 256*128^15*C) (D := 15)
  refine ⟨N,fun n hn j hj => ?_⟩
  have h1 : j ≤ 128*tau n := hj.trans (Nat.mul_le_mul_left _ (by unfold tlog tau; omega))
  calc
    _ ≤ 256*(128*tau n)^15*(C*n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
    _ = (256*128^15*C*tau n^15)*n := by ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (h n hn)

theorem charge {b R C j n s B r N k : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hN : N ≤ 2^(2*n)) (hb : B ≤ n^2) (hr : r ≤ R*j)
    (hk : k ≤ N^b*N^(8+tau C+15*tau j)) (hs : s*tau n ≤ n) :
    ((r+1) * (k * (N * (B+1))^r)) *
      (N^(labelRate R*j) * (N * ((n^11)^s * N^(4*j)))) ≤
        2^(rate b R C*j*n) := by
  have h1 : B+1 ≤ 2^(2*n) := by
    rw [mul_comm 2 n,pow_mul]
    exact Nat.succ_le_of_lt (hb.trans_lt (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)))
  have h2 : 8+tau C+15*tau j ≤ (53+tau C)*j := by
    have := Nat.le_mul_of_pos_right (tau C) hj
    have hw : tau j ≤ 3*j := by unfold tau; have := Nat.log_le_self 2 j; omega
    rw [add_mul]
    omega
  have hk' : k ≤ (2^(2*n))^(b*j) * (2^(2*n))^((53+tau C)*j) :=
    hk.trans (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hN _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _)
        (Nat.le_mul_of_pos_right _ hj)))
      ((Nat.pow_le_pow_left hN _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h2)))
  have hr' : r+1 ≤ 2^(R*j*n) :=
    (Nat.lt_two_pow_self (n := r)).trans_le (Nat.pow_le_pow_right (by decide) (hr.trans (Nat.le_mul_of_pos_right _ (by omega))))
  have hd : (N * (B+1))^r ≤ (2^(2*n)*2^(2*n))^(R*j) :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) r).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) hr)
  have ht : (n^11)^s ≤ 2^(11*j*n) := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (lt_pow_tau n).le 11) s).trans ?_
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = 11*(s*tau n) := by ring
      _ ≤ 11*(j*n) := Nat.mul_le_mul_left _ (hs.trans (Nat.le_mul_of_pos_left _ hj))
      _ = _ := by ring
  have hN' : N ≤ 2^(2*j*n) := hN.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hj)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul hr' (Nat.mul_le_mul hk' hd))
    (Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (Nat.mul_le_mul hN'
      (Nat.mul_le_mul ht (Nat.pow_le_pow_left hN _))))).trans ?_
  simp only [← Nat.pow_add, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold rate
  exact le_of_eq (by ring)

theorem rows_small {c d n s j w : ℕ} (hq : (bandLog c d n)^4 ≤ tau n)
    (hj : j ≤ 128*tlog n) (hw : w ≤ 2^(c * tau j^d)) (hs : s = 4*j^3*w) :
    s*tau n ≤ n := by
  obtain ⟨ht,_,hs'⟩ := bandLog_rows hj hw
  rw [hs]
  exact (Nat.mul_le_mul hs' ht).trans ((pow_two _).symm.le.trans
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : 2 ≤ 100)).trans
      (bandLog_small hq).1))

theorem rate_eventually (b R u : ℕ) : ∃ M : ℕ, ∀ C ≥ M, 32*(rate b R C*u+1) ≤ C := by
  let K := 32*((2*b+2*53+5*R+2*labelRate R+21+2)*u+1)
  obtain ⟨M,hM⟩ := polylog (K:=K) (D:=1)
  refine ⟨M, fun C hC => ?_⟩
  have h := hM C hC
  rw [pow_one] at h
  let a := 2*b+2*53+5*R+2*labelRate R+21
  have ht : 1 ≤ tau C := by unfold tau; omega
  have he : rate b R C ≤ (a+2)*tau C := by
    have := Nat.le_mul_of_pos_right a ht
    have e : rate b R C = a + 2*tau C := by unfold a rate; ring
    rw [e,add_mul]; omega
  exact (Nat.mul_le_mul_left 32 (Nat.add_le_add (Nat.mul_le_mul_right u he) ht)).trans
    ((le_of_eq (by unfold K a; ring)).trans h)

end PaperII.IID
