module

public import PaperII.Entropy.Maximum
public import Mathlib.GroupTheory.QuotientGroup.Simple

@[expose] public section

/-! A peak maximizer is uniform on a normal subgroup. -/
noncomputable section
open Finset Real
open scoped Classical
namespace PaperII.Entropy
variable {G Ω : Type*} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
variable {a b : ℝ} {p : G → ℝ}

lemma Best.fixed (hp : Best Ω a b p) (hb : 0 ≤ b) (t z : G) :
    p (z*t) = conv (fun x => p (x*t)) p z := by
  let q := fun x => p (x*t)
  have hq := shift_law hp.prob t
  have hc := conv_law hq hp.prob
  have eq : score Ω a b q = score Ω a b p := shift_score Ω a b p t
  have u (x : G) := hp.bound (row q p x) (row_nn hq.1 hp.prob.1 x)
  have lo : score Ω a b p ≤ ∑ x, score Ω a b (row q p x) := by
    linarith only [eq,score_chain Ω a b hb hq hp.prob,hp.top _ hc]
  have cap : (∑ x, mass (row q p x) * score Ω a b p) = score Ω a b p := by
    rw [← sum_mul,show ∑ x, mass (row q p x) = 1 from hc.2,one_mul]
  have eqs := (sum_eq_sum_iff_of_le (s := univ) (fun x _ => (u x).1)).mp
    (le_antisymm (sum_le_sum fun x _ => (u x).1) (cap.le.trans lo))
  have d (x : G) : q x ≤ conv q p x := by
    apply le_of_mul_le_mul_right _ hp.pos
    simpa only [conv,row,inv_one,mul_one] using (u x).2 (eqs x (mem_univ x))
  exact (sum_eq_sum_iff_of_le (s := univ) (fun x _ => d x)).mp
    (hq.2.trans hc.2.symm) z (mem_univ z)

lemma Best.flip (hp : Best Ω a b p) (hb : 0 ≤ b) {y : G} (hy : 0 < p y) (t : G) :
    p (t⁻¹ * y⁻¹ * t) = p 1 := by
  have bd (w : G) (_ : w ∈ univ) :
      p (t⁻¹ * w⁻¹ * t) * p w ≤ p 1 * p w :=
    mul_le_mul_of_nonneg_right (hp.high _) (hp.prob.1 w)
  have eq : ∑ w, p (t⁻¹ * w⁻¹ * t) * p w = ∑ w, p 1 * p w := by
    rw [← mul_sum,show ∑ w, p w = 1 from hp.prob.2,mul_one]
    exact (hp.fixed hb t t⁻¹).symm.trans (by rw [inv_mul_cancel])
  exact mul_right_cancel₀ hy.ne' ((sum_eq_sum_iff_of_le bd).mp eq y (mem_univ y))

lemma Best.flat (hp : Best Ω a b p) (hb : 0 ≤ b) {y : G} (hy : 0 < p y) :
    p y = p 1 := by
  have d : p y⁻¹ = p 1 := by simpa using hp.flip hb hy 1
  simpa using hp.flip hb (hp.pos.trans_eq d.symm) 1

theorem Best.dichotomy [IsSimpleGroup G] (hp : Best Ω a b p) (hb : 0 ≤ b) :
    (∀ x, x ≠ 1 → p x = 0) ∨ ∀ x, p x = p 1 := by
  let K : Subgroup G := {
    carrier := {x | 0 < p x}
    one_mem' := hp.pos
    inv_mem' := by
      intro x hx
      simpa using hp.pos.trans_eq (hp.flip hb (y := x) hx 1).symm
    mul_mem' := by
      intro x y hx hy
      have d := le_mass (row_nn hp.prob.1 hp.prob.1 (x*y)) y
      have e : p (x*y) = conv p p (x*y) := by simpa using hp.fixed hb 1 (x*y)
      change 0 < p (x*y)
      rw [e]
      refine lt_of_lt_of_le ?_ d
      simpa [row] using mul_pos (show 0 < p x from hx) (show 0 < p y from hy) }
  have hn : K.Normal := by
    refine ⟨fun x hx t => ?_⟩
    have v : 0 < p x⁻¹ := K.inv_mem hx
    change 0 < p (t * x * t⁻¹)
    simpa using hp.pos.trans_eq (hp.flip hb v t⁻¹).symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with he|he
  · left
    intro x hx
    exact le_antisymm (le_of_not_gt fun h => hx (Subgroup.mem_bot.mp
      (show x ∈ (⊥ : Subgroup G) from he.le (show x ∈ K from h)))) (hp.prob.1 x)
  · exact Or.inr fun x => hp.flat hb (show x ∈ K from he.ge (Subgroup.mem_top x))

end PaperII.Entropy
