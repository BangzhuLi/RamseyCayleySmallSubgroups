module

public import PaperII.Scale
public import Ramsey.Local
public import Ramsey.ProperLarge
public import Ramsey.Tree

@[expose] public section

namespace PaperII.IID
open Ramsey.Transfer Ramsey.Scales Finset
set_option autoImplicit false

def Cover (G : Type) [Group G] [Fintype G] [DecidableEq G] (n a m j : ℕ) : Prop :=
  ∃ Q : Finset (Finset G), Q.card ≤ 2^(a*j*n) ∧
    (∀ Y ∈ Q, Y.card ≤ n^12) ∧
    ∀ A ∈ batch (univ : Finset G) m j, ∃ Y ∈ Q, A ⊆ Y

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def LocalEstimate : Prop :=
  ∀ {G : Type} [Group G] [DecidableEq G] (Y : Finset G) (b k L : ℕ),
    1 ≤ k → 1 ≤ L → 64*L^2 ≤ b → b ≤ 2^L →
    (batch Y b k).card ≤ Y.card^(b/L + 512*k*L^2) * (96*k)^b

private theorem log_size {n C : ℕ} (hC : C ≤ tlog n) :
    C * n < 2^(2 * tlog n + 1) := by
  have hc : C ≤ 2^tlog n := hC.trans Nat.lt_two_pow_self.le
  have hL : n < 2^(tlog n+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine (Nat.mul_le_mul_right _ hc).trans_lt ?_
  have h := Nat.mul_lt_mul_of_pos_left hL (Nat.two_pow_pos (tlog n))
  rwa [← pow_add, ← add_assoc, ← two_mul] at h

theorem exp_base (a : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, a*k ≤ 2^(k/16) := by
  obtain ⟨N,hN⟩ := polylog (K := 16*(a+1)) (D := 1)
  refine ⟨N, fun k hk => ?_⟩
  have h := hN k hk
  rw [pow_one] at h
  have h1 := Nat.le_mul_of_pos_right a (show 0 < tau k by unfold tau; omega)
  have h2 : a + tau k ≤ k/16 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith
  calc
    _ ≤ 2^a * 2^tau k := Nat.mul_le_mul Nat.lt_two_pow_self.le (lt_pow_tau k).le
    _ = 2^(a + tau k) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h2

/-- Width parameter in the local count. -/
def width (t : ℕ) := 2048 * t

def Work (n : ℕ) : Prop :=
  64*(width (tlog n))^2 ≤ n ∧
  32*tlog n * (512 * (128 * tlog n) * (width (tlog n))^2) ≤ n

theorem work_eventually : ∃ N : ℕ, ∀ n ≥ N, Work n := by
  obtain ⟨N,h⟩ := polylog (K := 64*2048^2) (D := 2)
  obtain ⟨M,g⟩ := polylog (K := 32*512*128*2048^2) (D := 4)
  refine ⟨N+M+1, fun n hn => ?_⟩
  have hL : n ≤ n+1 := by omega
  have he : tlog n ≤ tau (n) := by unfold tlog tau; omega
  constructor
  · calc
      _ = 64 * 2048^2 * (tlog n)^2 := by unfold width; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans (h _ (by omega))
  · calc
      _ = 32*512*128*2048^2 * (tlog n)^4 := by unfold width; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4)).trans (g _ (by omega))

private theorem local_bits {n k : ℕ} (hw : Work n) (hk : k ≤ 128 * tlog n) (b : ℕ) :
    32*tlog n * (b/width (tlog n) + 512*k*(width (tlog n))^2) ≤ b/64 + n := by
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h := Nat.div_mul_le_self b (width (tlog n))
    exact le_trans (le_of_eq (by unfold width; ring)) h
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hk))).trans hw.2

private theorem within_containers {n a m j b k : ℕ}
    (loc : LocalEstimate) (hQ : Cover G n a m j) (ht : 1 ≤ tlog n) (hw : Work n)
    (hb : n ≤ b) (hb' : b ≤ 2^width (tlog n)) (hk : 1 ≤ k) (hk' : k ≤ 128 * tlog n)
    (F : Finset (Finset G))
    (hF : ∀ W ∈ F, W.card = b ∧ (diff W).card ≤ k*b ∧
      ∃ A ∈ batch (univ : Finset G) m j, W ⊆ A) :
    F.card ≤ 2^(a*j*n + (b/64 + n)) * (96*k)^b := by
  obtain ⟨Q,hcount,hsize,hcover⟩ := hQ
  have hsub : F ⊆ Q.biUnion (fun Y => batch Y b k) := by
    intro W hW
    obtain ⟨hw, hdiff, A,ha,hWA⟩ := hF W hW
    obtain ⟨Y,hY,hAY⟩ := hcover A ha
    exact mem_biUnion.mpr ⟨Y,hY,mem_batch.mpr ⟨hWA.trans hAY, hw,hdiff⟩⟩
  have hN : n^12 ≤ 2^(32*tlog n) := by
    have h1 : n ≤ 2^(tlog n + 1) := (Nat.le_succ n).trans
      (Nat.lt_pow_succ_log_self (by decide) _)
    have h2 := Nat.pow_le_pow_left h1 12
    rw [← Nat.pow_mul] at h2
    exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlocal : ∀ Y ∈ Q, (batch Y b k).card ≤ 2^(b/64 + n) * (96*k)^b := by
    intro Y hY
    refine (loc Y b k (width (tlog n)) hk (by unfold width; omega)
      (hw.1.trans hb) hb').trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.pow_le_pow_left ((hsize Y hY).trans hN) _).trans
      ((Nat.pow_mul _ _ _).symm.le.trans
        (Nat.pow_le_pow_right (by decide) (local_bits hw hk' b)))
  have hu := sum_le_card_nsmul Q (fun Y => (batch Y b k).card) _ hlocal
  rw [nsmul_eq_mul] at hu
  rw [pow_add, Nat.mul_assoc]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (hu.trans (Nat.mul_le_mul_right _ hcount)))

private theorem absorb {w b x t z : ℕ}
    (hw : 32*(w+t) ≤ z*b) (hz : 1 ≤ z) (hx : x ≤ 2^(z/16)) :
    2^(w + (b/64 + t)) * x^b ≤ 2^(z*b/8) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx b)).trans ?_
  rw [← Nat.pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 : 16*(z/16*b) ≤ z*b := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.le_mul_of_pos_left b hz
  omega

private theorem width_ok {n C : ℕ} (ht : 1 ≤ tlog n) (hc : C ≤ tlog n) :
    C * n ≤ 2 ^ width (tlog n) :=
  (log_size hc).le.trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

private theorem small_estimate {n a u C : ℕ} (loc : LocalEstimate)
    (hQ : Cover G n a (C*n) u) (hw : Work n)
    (hu : 1 ≤ u) (ht : u*C ≤ tlog n) (hc : 32*(a*u+1) ≤ C)
    (hbase : (96*u)*C ≤ 2^(C/16)) :
    (smallPool G (C*n) (n) u).card ≤ 2^(C*n/8) := by
  have hC : 1 ≤ C := by omega
  have hct : C ≤ tlog n := (Nat.le_mul_of_pos_left _ hu).trans ht
  have hcp := Nat.le_mul_of_pos_left (n) hC
  have hloc := within_containers loc hQ (by omega) hw (le_refl _)
    (hcp.trans (width_ok (by omega) hct)) (Nat.mul_pos hu hC) (by omega : u*C ≤ 128*tlog n)
    (smallPool G (C*n) (n) u) (by
      intro W hW
      obtain ⟨A,hA,hW⟩ := mem_biUnion.mp hW
      obtain ⟨hsub,hsz⟩ := mem_filter.mp hW
      have hWA := mem_powerset.mp hsub
      refine ⟨hsz,?_,A,hA,hWA⟩
      rw [Nat.mul_assoc]
      exact (card_le_card (diff_mono hWA)).trans (mem_batch.mp hA).2.2)
  rw [mul_assoc] at hbase
  refine hloc.trans (absorb ?_ hC hbase)
  rw [← Nat.succ_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hc

private theorem medium_estimate {n a j C : ℕ} (loc : LocalEstimate)
    (hQ : Cover G n a (C*n) j) (hw : Work n)
    (hj : 1 ≤ j) (hjt : j ≤ 128*tlog n) (ht : C ≤ tlog n) (hc : 32*(a+1) ≤ C)
    (hbase : 96*j ≤ 2^(j/16)) :
    (batch (univ : Finset G) (C*n) j).card ≤ 2^(j*(C*n)/8) := by
  have hC : 1 ≤ C := by omega
  have hcp := Nat.le_mul_of_pos_left (n) hC
  have hloc := within_containers loc hQ (by omega) hw hcp
    (width_ok (by omega) ht) hj hjt (batch (univ : Finset G) (C*n) j)
    (fun A hA => ⟨(mem_batch.mp hA).2.1, (mem_batch.mp hA).2.2, A, hA, Subset.rfl⟩)
  refine hloc.trans (absorb ?_ hj hbase)
  calc
    _ ≤ 32 * (a*j*n + j*n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hj) _)
    _ = j * (32*(a+1)*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)

private theorem large_estimate {n c j C : ℕ}
    (hN : Fintype.card G ≤ 2^(2*n))
    (hglob : (batch (univ : Finset G) (C*n) j).card ≤
      (Fintype.card G) ^ (c*(j+tlog n)) * (2*(C*n))^(3*(C*n)))
    (ht : C ≤ tlog n) (ht' : 4 ≤ tlog n) (_hL : 1 ≤ n)
    (hc : 64*c ≤ C) (hj : 128*tlog n < j) :
    (batch (univ : Finset G) (C*n) j).card ≤ 2^(j*(C*n)/8) := by
  have hM : 2 * (C*n) ≤ 2^(2*tlog n+2) := by
    rw [pow_succ' 2 (2*tlog n + 1)]
    exact Nat.mul_le_mul_left _ (log_size ht).le
  have he1 : 16 * (2*n*(c*(j+tlog n))) ≤ j*(C*n) := by
    calc
      _ ≤ 16 * (2*n*(c*(j+j))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = j*(64*c*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  have he2 : 16 * ((2*tlog n+2)*(3*(C*n))) ≤ j*(C*n) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine hglob.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hN _)
      (Nat.pow_le_pow_left hM _)).trans ?_)
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- An unconditional probability estimate once the two finite counts and
the structural containers are available. -/
theorem wide_transfer {n a c u C : ℕ} (loc : LocalEstimate)
    (hN : Fintype.card G ≤ 2^(2*n))
    (glob : ∀ j, 128*tlog n < j →
      (batch (univ : Finset G) (C*n) j).card ≤
        (Fintype.card G) ^ (c*(j+tlog n)) * (2*(C*n))^(3*(C*n)))
    (hQ : ∀ j, 1 ≤ j → j ≤ 128*tlog n → Cover G n a (C * n) j)
    (hw : Work n) (ht : 4 ≤ tlog n) (hL : 6*C + 1 ≤ n) (hCT : u*C ≤ tlog n)
    (hu : 1 ≤ u) (hC : 32*(a*u+1) ≤ C) (hC' : 64*c ≤ C)
    (hsmall : 96*u*C ≤ 2^(C/16)) (hmid : ∀ j ≥ u, 96*j ≤ 2^(j/16)) :
    (bad G (C*n)).card * 2^(C*n/8) ≤ 4*(C*n+3)*total G := by
  have hcp : 1 ≤ C := by omega
  have hUT : u ≤ tlog n := (Nat.le_mul_of_pos_right _ hcp).trans hCT
  have hct : C ≤ tlog n := (Nat.le_mul_of_pos_left _ hu).trans hCT
  have hca : 32*(a+1) ≤ C := by have := Nat.le_mul_of_pos_right a hu; omega
  have hb := Nat.le_mul_of_pos_left (n) hcp
  refine finite_reduction _ _ _ (by omega) hu hb ?_
    (small_estimate loc (hQ u hu (by omega)) hw hu hCT hC hsmall) ?_
  · calc
      _ = (6*C+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hL
  · intro j hj
    have hpos := hu.trans hj
    by_cases h : j ≤ 128*tlog n
    · exact medium_estimate loc (hQ j hpos h) hw hpos h hct hca (hmid j hj)
    · exact large_estimate hN (glob _ (by omega)) hct ht (by omega) hC' (by omega)



theorem local_estimate : LocalEstimate := by
  intro G _ _ Y b k L hk hL hb hb'
  exact Ramsey.Local.local_count Y b k L hk hL hb hb'


theorem global_estimate {n C : ℕ} (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hm : 64 ≤ C*n) (hc : C ≤ tlog n) (j : ℕ) (hj : 128*tlog n < j) :
    (batch (univ : Finset G) (C*n) j).card ≤
    Fintype.card G ^ (100000 * (j+tlog n)) * (2*(C*n))^(3*(C*n)) := by
  have h : 1 ≤ j := by omega
  have H := Ramsey.Tree.count (univ : Finset G) (C*n) j
    (10000*(j+Nat.log 2 (C*n)+1)) (by omega) (by
      intro A hA
      obtain ⟨_,he,hd⟩ := mem_batch.mp hA
      rw [← he] at hm hd ⊢
      exact Ramsey.Proper.large A j hm h hd)
  rw [card_univ] at H
  refine H.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos ?_))
  have := Nat.log_lt_of_lt_pow (by omega : C*n ≠ 0) (log_size hc)
  omega
end PaperII.IID
