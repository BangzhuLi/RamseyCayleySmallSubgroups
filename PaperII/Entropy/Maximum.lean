module

public import PaperII.Entropy.Product

@[expose] public section

noncomputable section
open Finset Real
open scoped Classical
namespace PaperII.Entropy
variable {G Ω : Type*} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]

lemma compact_law (X : Type*) [Fintype X] : IsCompact {p : X → ℝ | law p} := by
  have a : IsClosed {p : X → ℝ | ∀ x, 0 ≤ p x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have b : IsClosed {p : X → ℝ | mass p = 1} := by
    unfold mass
    exact isClosed_eq (by fun_prop) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : X → ℝ)) (b := 1))
    (a.inter b) ?_
  intro p hp
  change law p at hp
  exact ⟨hp.1,fun x => (le_mass hp.1 x).trans_eq hp.2⟩

lemma cont_ent {X Z : Type*} [Fintype X] [TopologicalSpace Z] {s : Set Z}
    (f : Z → X → ℝ) (c : ∀ i, Continuous fun t => f t i)
    (nn : ∀ t ∈ s, ∀ i, 0 ≤ f t i) : ContinuousOn (fun t => ent (f t)) s := by
  refine ContinuousOn.sub ?_ ?_
  · apply continuousOn_finsetSum
    exact fun i _ => continuous_h.comp (c i).continuousOn (fun t ht => nn t ht i)
  · exact continuous_h.comp (continuous_finsetSum _ (fun i _ => c i)).continuousOn
      (fun t ht => mass_nn (nn t ht))

variable (Ω : Type*) [Fintype Ω] [MulAction G Ω]
def score (a b : ℝ) (p : G → ℝ) := a * ent p - b * obs Ω p

lemma continuous_score (a b : ℝ) :
    ContinuousOn (score Ω a b) {p : G → ℝ | law p} := by
  apply ContinuousOn.sub (continuousOn_const.mul
    (cont_ent (s := {p : G → ℝ | law p}) (fun p : G → ℝ => p) (fun i => continuous_apply i) (fun _ hp => hp.1)))
  apply continuousOn_const.mul
  refine continuousOn_finsetSum _ fun i _ => ?_
  apply cont_ent (fun p : G → ℝ => act p i)
  · intro j
    exact continuous_finsetSum _ (fun x _ => continuous_apply x)
  · exact fun _ hp => push_nn hp.1 _

lemma shift_score (a b : ℝ) (p : G → ℝ) (t : G) :
    score Ω a b (fun x => p (x*t)) = score Ω a b p := by
  have v (i : Ω) : act (fun x => p (x*t)) i = act p (t⁻¹ • i) := by
    ext j
    simp only [act,push,sum_filter]
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro x
    simp [mul_smul]
  have w : obs Ω (fun x => p (x*t)) = obs Ω p :=
    Fintype.sum_equiv (MulAction.toPerm t⁻¹) _ _ fun i => congrArg ent (v i)
  rw [score,w,score,ent,ent,show mass (fun x => p (x*t)) = mass p from translate p t,
    show raw (fun x => p (x*t)) = raw p from translate (fun x => h (p x)) t]

lemma score_scale (a b c : ℝ) (p : G → ℝ) :
    score Ω a b (fun x => c*p x) = c * score Ω a b p := by
  simp only [score,obs,act,push_scale,ent_scale,← mul_sum]
  ring

lemma score_chain (a b : ℝ) (hb : 0 ≤ b) {p q : G → ℝ} (hp : law p) (hq : law q) :
    score Ω a b p + score Ω a b q ≤
      score Ω a b (conv p q) + ∑ z, score Ω a b (row p q z) := by
  simp only [score,sum_sub_distrib,← mul_sum]
  linarith only [congrArg (a * ·) (chain hp hq),mul_le_mul_of_nonneg_left (obs_chain Ω hp hq) hb]

structure Best (a b : ℝ) (p : G → ℝ) : Prop where
  prob : law p
  top : ∀ q : G → ℝ, law q → score Ω a b q ≤ score Ω a b p
  peak : ∀ q : G → ℝ, law q → score Ω a b q = score Ω a b p → q 1 ≤ p 1

theorem best_exists (a b : ℝ) (G : Type*) [Group G] [Fintype G] [MulAction G Ω] :
    ∃ p : G → ℝ, Best Ω a b p := by
  let s := {p : G → ℝ | law p}
  have ne : s.Nonempty := by
    refine ⟨fun x => if x = 1 then 1 else 0,fun x => ?_,?_⟩
    · dsimp; split <;> simp
    · simp [mass]
  obtain ⟨p,hp,m⟩ := (compact_law G).exists_isMaxOn ne (continuous_score Ω a b)
  have hc : IsCompact (s ∩ (score Ω a b) ⁻¹' {score Ω a b p}) :=
    (compact_law G).of_isClosed_subset ((continuous_score Ω a b).preimage_isClosed_of_isClosed (compact_law G).isClosed isClosed_singleton) Set.inter_subset_left
  obtain ⟨q,⟨hq,eq⟩,l⟩ := hc.exists_isMaxOn ⟨p,hp,rfl⟩ (continuous_apply 1).continuousOn
  change score Ω a b q = score Ω a b p at eq
  exact ⟨q,hq,fun _ hr => (m hr).trans_eq eq.symm,fun _ hr e => l ⟨hr,e.trans eq⟩⟩

variable {Ω} {a b : ℝ} {p : G → ℝ}

lemma shift_law (hp : law p) (t : G) : law (fun x => p (x*t)) :=
  ⟨fun _ => hp.1 _,(translate p t).trans hp.2⟩

lemma Best.high (hp : Best Ω a b p) (t : G) : p t ≤ p 1 := by
  simpa using hp.peak _ (shift_law hp.prob t) (shift_score Ω a b p t)

lemma Best.pos (hp : Best Ω a b p) : 0 < p 1 := by
  by_contra! h
  have e (x : G) := le_antisymm ((hp.high x).trans h) (hp.prob.1 x)
  have w := hp.prob.2
  simp [mass,e] at w

lemma Best.bound (hp : Best Ω a b p) (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) :
    score Ω a b q ≤ mass q * score Ω a b p ∧
    (score Ω a b q = mass q * score Ω a b p → q 1 ≤ mass q * p 1) := by
  rcases (mass_nn hq).eq_or_lt with h|h
  · have e : q = fun _ => 0 := funext fun x =>
      le_antisymm ((le_mass hq x).trans_eq h.symm) (hq x)
    rw [← h,e]
    simp [score,ent,obs,act,push,raw,mass]
  let r := fun x => (mass q)⁻¹ * q x
  have hr : law r := ⟨fun i => mul_nonneg (inv_nonneg.mpr h.le) (hq i),
    (mass_scale _ _).trans (inv_mul_cancel₀ h.ne')⟩
  have e : score Ω a b q = mass q * score Ω a b r := by
    rw [← score_scale]
    simp only [r,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]
  rw [e]
  refine ⟨mul_le_mul_of_nonneg_left (hp.top r hr) h.le,fun he => ?_⟩
  have l := hp.peak r hr (mul_left_cancel₀ h.ne' he)
  exact (inv_mul_le_iff₀ h).mp l

end PaperII.Entropy
