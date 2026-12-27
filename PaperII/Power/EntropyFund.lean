module

public import PaperII.Power.AlignSylow
public import PaperII.Entropy.Iteration

@[expose] public section

noncomputable section
open Finset Subgroup
open scoped Classical
namespace PaperII.Power.Flex
open Tower
universe u

lemma max_index_bits {n U b : ℕ} (hn : n ≠ 0) (hp : 0 < U)
    (mx : ∀ p ∈ support6 n, p ^ n.factorization p ≤ U)
    (bdef : b = Nat.log 2 U) {m : ℕ} (dm : m ∣ n) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) :
    m < 2^(2^(2*b+1)) := by
  have m0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn dm
  have sub := support_of_index dm hn h2 h3
  have ub (p : ℕ) (h : p ∈ m.primeFactors) :
      p ^ m.factorization p ≤ U :=
    (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors h).pos
      ((Nat.factorization_le_iff_dvd m0 hn).mpr dm p)).trans (mx p (sub h))
  have width : m.primeFactors.card ≤ U := by
    have ss : m.primeFactors ⊆ Icc 1 U := by
      intro p h
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
      have v : 1 ≤ m.factorization p :=
        (pr.pow_dvd_iff_le_factorization m0).mp (by rwa [pow_one])
      exact mem_Icc.mpr ⟨pr.pos,(by simpa using (Nat.pow_le_pow_right pr.pos v).trans (ub p h))⟩
    simpa [Nat.card_Icc] using card_le_card ss
  have u : U < 2^(b+1) := by rw [bdef]; exact Nat.lt_pow_succ_log_self (by decide) _
  have l : b+1 ≤ 2^b := by
    clear * - b
    induction b with
    | zero => decide
    | succ b ih => rw [pow_succ]; omega
  calc
    _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization m0
    _ ≤ ∏ _p ∈ m.primeFactors, U := Finset.prod_le_prod ub
    _ ≤ U^U := by rw [prod_const]; exact Nat.pow_le_pow_right hp width
    _ ≤ (2^(b+1))^U := Nat.pow_le_pow_left u.le _
    _ = 2^((b+1)*U) := (pow_mul _ _ _).symm
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [show 2*b+1 = b+(b+1) by omega,pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right U l) (Nat.mul_lt_mul_of_pos_left u (by positivity))

/-- The maximizing external prime and its full power are chosen before H.
The same four works for every finite simple group, with no CFSG input. -/
theorem entropy_funded (S : Type u) [Group S] [Finite S] [IsSimpleGroup S]
    (non : (support6 (Nat.card S)).Nonempty) : Funded (cost 4) S := by
  let n := Nat.card S
  have hn : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨l,hl,maxL⟩ := exists_max_image (support6 n) (fun p => p ^ n.factorization p) non
  obtain ⟨lp,ld,lg,lc⟩ := info6 hl
  let U := l ^ n.factorization l
  let b := Nat.log 2 U
  have lu : l ≤ U := by
    have h : 1 ≤ n.factorization l :=
      (lp.pow_dvd_iff_le_factorization hn).mp (by rwa [pow_one])
    simpa using Nat.pow_le_pow_right lp.pos h
  have b2 : 2 ≤ b := Nat.le_log_of_pow_le (by decide) (lg.trans lu)
  have up : 0 < U := lp.pos.trans_le lu
  have pay : 2*(2*b+1)+2 ≤ cost 4 b := by
    have w : b+4 ≤ width 4 b :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right 4 (by positivity)) b
    exact le_trans (by nlinarith : 2*(2*b+1)+2 ≤ (b+4)*b) (Nat.mul_le_mul_right b w)
  refine ⟨l,n.factorization l,b,lp,lc,Nat.ordProj_dvd n l,
    Nat.pow_log_le_self 2 up.ne',?_⟩
  intro H h2 h3
  have lim := max_index_bits hn up maxL (show b = _ from rfl) H.index_dvd_card h2 h3
  obtain ⟨k,w,hk,g⟩ := Entropy.relative (2*b+1) H lim
  exact ⟨k,w,hk.trans pay,g⟩

theorem entropy_residual : Residual.{u} := by
  refine ⟨4,?_⟩
  intro S _ _ _ ho
  exact entropy_funded S (card_pos.mp (lt_trans (by decide : 0 < 3) ho.1.2.1))

end PaperII.Power.Flex
