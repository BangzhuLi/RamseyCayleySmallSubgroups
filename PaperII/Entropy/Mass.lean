module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite, not necessarily normalized, measures. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace PaperII.Entropy
variable {X Y : Type*} [Fintype X] [Fintype Y]

def mass (p : X → ℝ) := ∑ x, p x
def law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ mass p = 1
def h (x : ℝ) := -(x * log x)
def raw (p : X → ℝ) := ∑ x, h (p x)
def ent (p : X → ℝ) := raw p - h (mass p)

@[simp] lemma h_zero : h 0 = 0 := by simp [h]
@[simp] lemma h_one : h 1 = 0 := by simp [h]

lemma h_mul (x y : ℝ) : h (x*y) = x*h y + y*h x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold h
  rw [Real.log_mul hx hy]
  ring

lemma continuous_h : ContinuousOn h (Set.Ici 0) := by
  intro x _
  rcases eq_or_ne x 0 with rfl|hx
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt,h_zero]
    have v := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_inv_nhdsGT_zero
    unfold h
    simpa [Function.comp_def,h,div_eq_mul_inv,mul_comm] using v
  · exact (continuousAt_id.mul (continuousAt_log hx)).neg.continuousWithinAt

lemma mass_nn {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ mass p :=
  sum_nonneg fun x _ => hp x

lemma le_mass {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (x : X) : p x ≤ mass p :=
  single_le_sum (fun i _ => hp i) (mem_univ x)

lemma mass_scale (c : ℝ) (p : X → ℝ) : mass (fun x => c*p x) = c*mass p := by
  simp only [mass,mul_sum]

lemma raw_scale (c : ℝ) (p : X → ℝ) :
    raw (fun x => c*p x) = c*raw p + mass p*h c := by
  simp only [raw,h_mul,sum_add_distrib,mass,mul_sum,sum_mul]

lemma ent_scale (c : ℝ) (p : X → ℝ) : ent (fun x => c*p x) = c*ent p := by
  rw [ent,raw_scale,mass_scale,h_mul,ent]
  ring

lemma ent_log (p : X → ℝ) :
    ent p = ∑ x, p x * (log (mass p) - log (p x)) := by
  simp only [ent,raw,h,mul_sub,sum_sub_distrib,← sum_mul, sum_neg_distrib]
  unfold mass
  ring

lemma gibbs {p q : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sub : ∀ i, 0 < p i → 0 < q i) :
    ent p ≤ ∑ i, p i * (log (mass q) - log (q i)) := by
  by_cases ex : ∃ i, 0 < p i
  swap
  · push Not at ex
    have e (i : X) := le_antisymm (ex i) (hp i)
    simp [ent_log,e]
  obtain ⟨i,hi⟩ := ex
  have a := hi.trans_le (le_mass hp i)
  have b := (sub i hi).trans_le (le_mass hq i)
  let r := mass p / mass q
  have hr : 0 < r := div_pos a b
  have bound (x : X) : p x * (log (mass p) - log (p x)) ≤
      p x * (log (mass q) - log (q x)) + (r*q x - p x) := by
    rcases (hp x).eq_or_lt with hx|hx
    · simpa [← hx] using mul_nonneg hr.le (hq x)
    have hy := sub x hx
    have d := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hr hy) hx)) hx.le
    rw [Real.log_div (mul_pos hr hy).ne' hx.ne',Real.log_mul hr.ne' hy.ne',
        show log r = _ from Real.log_div a.ne' b.ne',mul_sub (p x) (_ / _) 1,
        mul_div_cancel₀ _ hx.ne'] at d
    linarith
  rw [ent_log]
  refine (sum_le_sum (s := univ) (fun x _ => bound x)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
  change _ + (r * mass q - mass p) ≤ _
  rw [show r * mass q = mass p from div_mul_cancel₀ _ b.ne']
  simp

lemma mix {Z : Type*} (s : Finset Z) (a : Z → X → ℝ) (ha : ∀ z i, 0 ≤ a z i) :
    ∑ z ∈ s, ent (a z) ≤ ent (fun i => ∑ z ∈ s, a z i) := by
  let q := fun i => ∑ z ∈ s, a z i
  have zle (z : Z) (hz : z ∈ s) := gibbs (ha z)
    (show ∀ i, 0 ≤ q i from fun i => sum_nonneg fun t _ => ha t i)
    (fun i hi => hi.trans_le (single_le_sum (fun t _ => ha t i) hz))
  refine (sum_le_sum zle).trans_eq ?_
  rw [sum_comm,ent_log]
  simp only [q,sum_mul]

def push (p : X → ℝ) (φ : X → Y) (j : Y) := ∑ x ∈ univ with φ x = j, p x

omit [Fintype Y] in
lemma push_nn {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (φ : X → Y) (j : Y) :
    0 ≤ push p φ j := sum_nonneg fun i _ => hp i

lemma push_mass (p : X → ℝ) (φ : X → Y) : mass (push p φ) = mass p :=
  sum_fiberwise univ φ p

omit [Fintype Y] in
lemma push_scale (c : ℝ) (p : X → ℝ) (φ : X → Y) :
    push (fun x => c*p x) φ = fun j => c*push p φ j := by
  ext j
  simp only [push,mul_sum]

lemma push_mix (p : X → Y → ℝ) (hp : ∀ x j, 0 ≤ p x j) (φ : X → Y) :
    ∑ x, ent (p x) ≤ ∑ k, ent (fun j => ∑ x ∈ univ with φ x = k, p x j) := by
  rw [← sum_fiberwise univ φ (fun x => ent (p x))]
  exact sum_le_sum fun _ _ => mix _ p hp

end PaperII.Entropy
