module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Pi
public import PaperII.Families.Upper
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

noncomputable section
namespace PaperII.Families
open PaperII.IID Multiplicative Finset
set_option autoImplicit false

def D (n : ℕ) := (Finset.range (2^(2^n)+1)).lcm (fun a => if a = 0 then 1 else a)

lemma Dpos (n : ℕ) : 0 < D n := by
  unfold D
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i _
  split <;> omega

lemma endpoint (n : ℕ) : 2^(2^n) ≤ D n := by
  apply Nat.le_of_dvd (Dpos n)
  have h : 2^(2^n) ∈ Finset.range (2^(2^n)+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  simpa [D] using Finset.dvd_lcm h (f := fun a : ℕ => if a = 0 then 1 else a)

/-- The tower modulus gives a nonzero natural number. -/
theorem d_ne (n : ℕ) : NeZero (D n) := ⟨(Dpos n).ne'⟩
attribute [instance] d_ne

abbrev Tower (n : ℕ) := Fin n → Multiplicative (ZMod (D n))

lemma tower_rank (n : ℕ) : Group.rank (Tower n) ≤ n := by
  classical
  let e (i : Fin n) : Tower n := fun j =>
    if i = j then ofAdd (1 : ZMod (D n)) else 1
  let S := Finset.univ.image e
  have gen : Subgroup.closure (S : Set (Tower n)) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = ∏ i : Fin n, e i ^ (x i).toAdd.val := by
      funext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp only [Pi.pow_apply, e, ite_true, ← ofAdd_nsmul, nsmul_eq_mul,
          mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · intro b _ hb
        simp [e,hb]
      · simp
    rw [hx]
    exact Subgroup.prod_mem _ fun i _ =>
      Subgroup.pow_mem _ (Subgroup.subset_closure (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)) _
  exact (Group.rank_le gen).trans (by simpa [S] using
    (Finset.card_image_le (s := (univ : Finset (Fin n))) (f := e)))

lemma tower_scale (n : ℕ) (hn : 1 ≤ n) :
    2^n ≤ Nat.log 2 (Nat.card (Tower n)) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_congr (Multiplicative.ofAdd (α := ZMod (D n))).symm,
    Nat.card_zmod]
  exact (endpoint n).trans (Nat.le_self_pow (by omega) _)

theorem tower_small (n : ℕ) (hn : 1 ≤ n) :
    IID.small (Tower n) ≤ Nat.card (Tower n)^4 := by
  let l := Nat.log 2 (Nat.card (Tower n))
  let t := Nat.log 2 l
  have he : 2^n ≤ l := tower_scale n hn
  have ht : n ≤ t := Nat.le_log_of_pow_le (by decide) he
  have hl : 0 < l := (pow_pos (by decide : 0 < 2) n).trans_le he
  apply small_of_rank
  calc
    (t+1)*(Group.rank (Tower n)+1) ≤ (t+1)*(t+1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ ((tower_rank n).trans ht))
    _ = (t+1)^2 := (pow_two _).symm
    _ ≤ 4*2^t := square_step _
    _ ≤ 4*l := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hl.ne')
    _ = l*4 := Nat.mul_comm _ _

def Question12_6 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ c : Colouring (Tower n),
    ∀ A : Finset (Tower n), Bad c A →
      (A.card : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n))

theorem question12_6_of_independent_bits (iid : IndependentBits) : Question12_6 := by
  obtain ⟨C,hC,h⟩ := iid 4
  obtain ⟨N,hN⟩ := h C le_rfl
  let K := max C (max N (2^4096))
  refine ⟨K, le_trans hC (le_max_left _ _),fun n hn => ?_⟩
  let G := Tower n
  let l := Nat.log 2 (Nat.card G)
  have hl : 1 ≤ l := (show 1 ≤ (2:ℕ)^n by exact Nat.one_le_pow n 2 (by decide)).trans
    (tower_scale n hn)
  have h2 : 2 ≤ Nat.card G := (Nat.log_pos_iff.mp hl).1
  have exists_nat : ∃ c : Colouring G, ∀ A : Finset G, Bad c A → A.card ≤ K*l := by
    classical
    by_cases hsmall : Nat.card G ≤ K
    · refine ⟨⟨fun _ => false, fun _ => rfl⟩,fun A _ => ?_⟩
      exact (show A.card ≤ Nat.card G by
        rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _).trans
        (hsmall.trans (Nat.le_mul_of_pos_right K hl))
    have hlarge := le_trans (le_max_right C (max N (2^4096))) (le_of_not_ge hsmall)
    obtain ⟨h1,hpow⟩ := max_le_iff.mp hlarge
    have hm : 2048*(1+1) ≤ C*l :=
      (Nat.le_log_of_pow_le (by decide : 1 < 2) hpow).trans (Nat.le_mul_of_pos_left _ hC)
    have ht := hN G h2 h1 (tower_small n hn)
    have hr := tail_to_rate G (C*l) 1 hm ht
    rw [mul_one] at hr
    obtain ⟨c,hc⟩ := existence_of_rate G _ hr
    exact ⟨c,fun A hA => (hc A hA).le.trans
      (Nat.mul_le_mul_right l (le_max_left _ _))⟩
  obtain ⟨c,hc⟩ := exists_nat
  refine ⟨c,fun A hA => ?_⟩
  have hlR : (l : ℝ) ≤ Real.logb 2 (Nat.card G) := by
    simpa [l] using Real.natLog_le_logb (Nat.card G) 2
  calc
    (A.card : ℝ) ≤ (K : ℝ) * l := by exact_mod_cast hc A hA
    _ ≤ _ := mul_le_mul_of_nonneg_left hlR (by positivity)

end PaperII.Families
