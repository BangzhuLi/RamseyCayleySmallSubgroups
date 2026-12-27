module

public import PaperII.Families.Scales
public import PaperII.Families.Torsion

@[expose] public section

noncomputable section
namespace PaperII.Families
open PaperII.IID
set_option autoImplicit false

/-- Intrinsic elementary abelian subgroup of rank r and characteristic p. -/
def Elementary (G : Type) [Group G] (p r : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ H : Subgroup G, Nat.card H = p^r ∧
    (∀ x y : H, x*y = y*x) ∧ ∀ x : H, x^p = 1

theorem elementary_rank (G : Type) [CommGroup G] [Finite G] [Nontrivial G] :
    ∃ p, Elementary G p (Group.rank G) := by
  obtain ⟨p,hp,_,he⟩ := prime_attains G
  exact ⟨p,hp,_,he,fun x y => mul_comm x y,fun x => Subtype.ext
    (show x.val^p = 1 from x.property)⟩

/-- The half-probability consequence needed from the variable-prime box lemma.
It is proved in PaperII.Families.Uniform. -/
def UniformBox : Prop :=
  ∃ R : ℕ, ∀ (G : Type) [Group G] [Finite G] (p r : ℕ), R ≤ r →
    Elementary G p r → Nat.card (Colouring G) ≤
      Nat.card {c : Colouring G // Event (r * Nat.log 2 r / 80) c} * 2

theorem rank_scale {r l C : ℕ} (hl : 0 < l) (hr : 2 ≤ r)
    (h : r * Nat.log 2 r / 80 < C * l) :
    r * (Nat.log 2 l + 1) ≤ (320*C+2) * l := by
  let t := Nat.log 2 l
  have ht : (t+1)^2 ≤ 4*l := (square_step t).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hl.ne'))
  change r * (t+1) ≤ _
  by_cases e : r^2 ≤ l
  · have h1 : (r*(t+1))^2 ≤ (2*l)^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul e ht).trans_eq (by ring)
    have h2 : r*(t+1) ≤ 2*l := by nlinarith
    exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have ha : t < 2*(Nat.log 2 r + 1) := by
    apply Nat.log_lt_of_lt_pow hl.ne'
    rw [Nat.mul_comm, pow_mul]
    exact (lt_of_not_ge e).trans (Nat.pow_lt_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r) (by decide))
  have hb : 1 ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide) (by simpa)
  have hc := (Nat.div_lt_iff_lt_mul (by decide : 0 < 80)).mp h
  nlinarith [Nat.mul_le_mul_left r (show t+1 ≤ 4*Nat.log 2 r by omega)]

theorem elementary_obstruction (box : UniformBox) (G : ℕ → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) (whp : Whp G) :
    ∃ B j : ℕ, 0 < B ∧ ∀ i ≥ j, ∀ p r, Elementary (G i) p r →
      r * (Nat.log 2 (Nat.log 2 (Nat.card (G i))) + 1) ≤ B * Nat.log 2 (Nat.card (G i)) := by
  obtain ⟨R,hR⟩ := box
  obtain ⟨C,_,hC⟩ := whp
  obtain ⟨s,hs⟩ := hC 2
  obtain ⟨t,ht⟩ := grow 2
  refine ⟨max (R+2) (320*C+2),max s t,by omega,?_⟩
  intro i hi p r E
  obtain ⟨h1,h2⟩ := max_le_iff.mp hi
  let l := Nat.log 2 (Nat.card (G i))
  have hl : 0 < l := (log_est (ht i h2)).1
  by_cases hr : r < R+2
  · exact Nat.mul_le_mul (hr.le.trans (le_max_left _ _)) (Nat.log_lt_self 2 hl.ne')
  apply le_trans _ (Nat.mul_le_mul_right l (le_max_right _ _))
  apply rank_scale hl (by omega)
  by_contra! h
  have inc : ∀ c : Colouring (G i), Event (r * Nat.log 2 r / 80) c → Event (C*l) c := by
    rintro c ⟨A,hA,hB⟩
    exact ⟨A,h.trans hA,hB⟩
  exact (hs i h1).not_ge ((hR _ p r (by omega) E).trans
    (Nat.mul_le_mul_right 2 (subprob inc)))

theorem loglog_est {n : ℕ} (hn : 4 ≤ n) :
    0 < Real.logb 2 (L n) ∧ Real.logb 2 (L n) ≤ (↑(Nat.log 2 (Nat.log 2 n) + 1) : ℝ) := by
  let l := Nat.log 2 n
  have hl : 2 ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have hl' : (1:ℝ) < L n := by
    apply lt_of_lt_of_le _ (log_est (n := n) (by omega)).2.1
    exact_mod_cast hl
  refine ⟨Real.logb_pos (by norm_num) hl',?_⟩
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith),Real.rpow_natCast]
  have h := Nat.lt_floor_add_one (Real.logb 2 n)
  rw [logFloor] at h
  apply h.le.trans
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l)

theorem rank_real_bound {n r B : ℕ} (hn : 4 ≤ n)
    (h : r * (Nat.log 2 (Nat.log 2 n) + 1) ≤ B * Nat.log 2 n) :
    (r:ℝ) * Real.logb 2 (L n) ≤ (B:ℝ) * L n := by
  apply (mul_le_mul_of_nonneg_left (loglog_est hn).2 (Nat.cast_nonneg r)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_est (n := n) (by omega)).2.1
    (Nat.cast_nonneg B))
  exact_mod_cast h

theorem abelian_lower (box : UniformBox) (G : ℕ → Type)
    [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) (whp : RealWhp G) : RankBound G := by
  obtain ⟨B,j,_,hj⟩ := elementary_obstruction box G grow ((whp_iff_real G grow).mpr whp)
  obtain ⟨s,hs⟩ := grow 4
  refine ⟨B,Nat.cast_nonneg _,max s j,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := max_le_iff.mp hi
  have hn := hs i h1
  let _ : Nontrivial (G i) := not_subsingleton_iff_nontrivial.mp (by
    intro e
    have he := Nat.card_eq_one_iff_unique.mpr (show Subsingleton (G i) ∧ Nonempty (G i)
      from ⟨e,inferInstance⟩)
    omega)
  obtain ⟨p,hp⟩ := elementary_rank (G i)
  rw [← mul_div_assoc,le_div_iff₀ (loglog_est hn).1]
  exact rank_real_bound hn (hj i h2 p _ hp)

theorem abelian_iff_of_bits_box (iid : IndependentBits) (box : UniformBox)
    (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : RealWhp G ↔ RankBound G :=
  ⟨abelian_lower box G grow,abelian_upper iid G grow⟩

end PaperII.Families
