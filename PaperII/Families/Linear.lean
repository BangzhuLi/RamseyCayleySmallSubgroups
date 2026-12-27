module

public import PaperII.Families.Blocks
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Filter PaperII.IID Matrix

/-- GL or SL (via B), then either the identity kernel or the scalar kernel.
The indexing type has size a+b, with the two blocks differing by at most one. -/
def Four (G : Type) [Group G] (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
    (f a b : ℕ), 1 ≤ f ∧ Nat.card F = p^f ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ a+1 ∧
    ∃ (B : Subgroup (Lin F (Idx a b))) (π : B →* G), Function.Surjective π ∧
      (B = ⊤ ∨ ∀ u : Lin F (Idx a b), u ∈ B ↔ u.val.det = 1) ∧
      (π.ker = ⊥ ∨ ∀ u : B, u ∈ π.ker ↔ ∃ c : F, u.val.val = c • (1 : Matrix _ _ F))

theorem presentation {G : Type} [Group G] {p : ℕ} (h : Four G p) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
    (f a b : ℕ), 1 ≤ f ∧ Nat.card F = p^f ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ a+1 ∧
    ∃ (B : Subgroup (Lin F (Idx a b))) (π : B →* G),
      Function.Surjective π ∧ ContainsSL B ∧ ScalarKernel π := by
  obtain ⟨_,F,fi,ff,fc,f,a,b,hf,hq,ha,hab,hb,B,π,onto,hB,hπ⟩ := h
  refine ⟨F,fi,ff,fc,f,a,b,hf,hq,ha,hab,hb,B,π,onto,?_,?_⟩
  · intro x hx
    rcases hB with e|e
    · rw [e]; exact Subgroup.mem_top _
    · exact (e x).mpr hx
  · intro x hx
    rcases hπ with e|e
    · rw [e,Subgroup.mem_bot] at hx
      subst x
      exact ⟨1,(one_smul F _).symm⟩
    · exact (e x).mp hx

theorem linear_block {G : Type} [Group G] [Finite G] {p : ℕ} (h : Four G p) :
    ∃ r : ℕ, 0 < r ∧ Elementary G p r ∧ L (Nat.card G) ≤ 5 * r * L p := by
  obtain ⟨F,fi,ff,fc,f,a,b,hf,hq,ha,hab,hb,B,π,onto,hB,hπ⟩ := presentation h
  have hu := block_sizes p f h.1 hq B hB π onto hπ
  have hc : f*((a+b)^2) ≤ 5*(f*(a*b)) := by
    rw [mul_left_comm 5]
    exact Nat.mul_le_mul_left _ (balanced_blocks ha hab hb)
  have hn := (hu.2.1.trans hu.2.2).trans (Nat.pow_le_pow_right h.1.pos hc)
  have hpos := Nat.mul_pos hf (Nat.mul_pos ha (ha.trans hab))
  refine ⟨f*(a*b),hpos,block_elementary p f h.1 hq B hB π hπ,?_⟩
  have ht := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0:ℝ) < Nat.card G by exact_mod_cast (Nat.card_pos (α := G)))
    (show (Nat.card G:ℝ) ≤ (p:ℝ)^(5*(f*(a*b))) by exact_mod_cast hn)
  rw [Real.logb_pow] at ht
  simpa [L] using ht

def PositiveLiminf (G : ℕ → Type) [∀ i, Finite (G i)] (p : ℕ → ℕ) : Prop :=
  0 < liminf (fun i => ((L (p i) / Real.logb 2 (L (Nat.card (G i))) : ℝ) : EReal)) atTop

theorem liminf_iff (G : ℕ → Type) [∀ i, Finite (G i)] (p : ℕ → ℕ) :
    PositiveLiminf G p ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ j : ℕ, ∀ i ≥ j,
      δ ≤ L (p i) / Real.logb 2 (L (Nat.card (G i))) := by
  constructor
  · intro h
    obtain ⟨δ,hδ,he⟩ := EReal.exists_between_coe_real h
    obtain ⟨j,hj⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf he)
    exact ⟨δ,EReal.coe_pos.mp hδ,j,fun i hi => (EReal.coe_lt_coe_iff.mp (hj i hi)).le⟩
  · rintro ⟨δ,hδ,j,hj⟩
    exact (EReal.coe_pos.mpr hδ).trans_le (le_liminf_of_le
      (h := eventually_atTop.mpr ⟨j,fun i hi => EReal.coe_le_coe_iff.mpr (hj i hi)⟩))

theorem linear_lower (box : UniformBox) (G : ℕ → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (p : ℕ → ℕ)
    (four : ∀ i, Four (G i) (p i)) (grow : Grows G) (whp : RealWhp G) :
    PositiveLiminf G p := by
  obtain ⟨B,j,hB,hj⟩ := elementary_obstruction box G grow ((whp_iff_real G grow).mpr whp)
  obtain ⟨s,hs⟩ := grow 4
  refine (liminf_iff G p).mpr ⟨1/(5*B),by positivity,max j s,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := max_le_iff.mp hi
  obtain ⟨r,hr,he,hest⟩ := linear_block (four i)
  have hx := rank_real_bound (hs i h2) (hj i h1 _ _ he)
  have hu := hx.trans (mul_le_mul_of_nonneg_left hest (Nat.cast_nonneg B))
  rw [div_le_div_iff₀ (by positivity) (loglog_est (hs i h2)).1]
  apply (mul_le_mul_iff_right₀ (show 0 < (r:ℝ) by positivity)).mp
  linarith

theorem sylow_cutoff {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    {δ : ℝ} (hd : 0 < δ) (h : δ ≤ L p / Real.logb 2 (L n)) :
    Nat.log p ((Nat.log 2 n)^3) ≤ ⌈3 / δ⌉₊ := by
  let l := Nat.log 2 n
  let k := Nat.log p (l^3)
  have hl : 2 ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ha : (p:ℝ)^k ≤ (l:ℝ)^3 := by
    exact_mod_cast Nat.pow_log_le_self p (show l^3 ≠ 0 by positivity)
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) ha
  rw [Real.logb_pow,Real.logb_pow] at ht
  have hx : (k:ℝ)*L p ≤ 3*Real.logb 2 (L n) :=
    ht.trans (by
      norm_num
      exact Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hl'
        (log_est (n := n) (by omega)).2.1)
  have hy := (le_div_iff₀ (loglog_est hn).1).mp h
  have hz : (k:ℝ) ≤ 3 / δ := by
    rw [le_div_iff₀ hd]
    apply (mul_le_mul_iff_left₀ (loglog_est hn).1).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k)).trans hx
  exact_mod_cast hz.trans (Nat.le_ceil _)
end PaperII.Families
