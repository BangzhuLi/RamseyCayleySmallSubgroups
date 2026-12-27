module

public import PaperII.Entropy.Normal
public import Mathlib.GroupTheory.Index

@[expose] public section

noncomputable section
open Finset Real MulAction
open scoped Classical
namespace PaperII.Entropy
variable {X G Ω : Type*} [Fintype X] [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]

def spike (s : Set X) (x : X) : ℝ := if x ∈ s then 1 else 0

lemma spike_sum (s : Set X) : mass (spike s) = (s.ncard : ℝ) := by
  simp [mass,spike]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma law.support {p : X → ℝ} (hp : law p) (s : Set X)
    (hs : ∀ x, 0 < p x → x ∈ s) : ent p ≤ log s.ncard := by
  have hq (x : X) : 0 ≤ spike s x := by unfold spike; split <;> simp
  refine (gibbs hp.1 hq (fun i hi => by simp [spike,hs i hi])).trans_eq ?_
  rw [spike_sum]
  calc
    _ = ∑ i, p i * log s.ncard := sum_congr rfl fun i _ => by by_cases e : i ∈ s <;> simp [spike,e]
    _ = _ := by rw [← sum_mul,show ∑ i, p i = 1 from hp.2,one_mul]

lemma law.nonneg {p : X → ℝ} (hp : law p) : 0 ≤ ent p := by
  rw [ent_log,hp.2,log_one]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hp.1 i)
    (sub_nonneg.mpr (log_nonpos (hp.1 i) ((le_mass hp.1 i).trans_eq hp.2)))

lemma law.flat {p : X → ℝ} (hp : law p) (c : ℝ) (eq : ∀ x, p x = c) :
    ent p = log (Nat.card X) := by
  have v := hp.2
  simp only [mass,eq,sum_const,card_univ,nsmul_eq_mul] at v
  have e : c = (Fintype.card X : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left (mul_comm _ _ |>.trans v)
  rw [ent_log,hp.2,log_one,Nat.card_eq_fintype_card]
  simp only [eq,e,Real.log_inv,zero_sub,neg_neg,← sum_mul]
  rw [← e,show (∑ _ : X, c) = 1 by simpa using v,one_mul]

def uniform (s : Set X) := fun x => (s.ncard : ℝ)⁻¹ * spike s x

lemma uniform_law {s : Set X} (hs : s.Nonempty) : law (uniform s) := by
  refine ⟨fun x => ?_,?_⟩
  · unfold uniform spike
    split <;> positivity
  · have pos : 0 < s.ncard := (Set.ncard_pos (Set.toFinite s)).mpr hs
    unfold uniform
    rw [mass_scale,spike_sum,inv_mul_cancel₀ (by positivity)]

lemma uniform_ent {s : Set X} (hs : s.Nonempty) : ent (uniform s) = log s.ncard := by
  rw [ent_log,(uniform_law hs).2,log_one]
  calc
    _ = ∑ x, uniform s x * log s.ncard := sum_congr rfl fun i _ => by
      by_cases hx : i ∈ s <;> simp [uniform,spike,hx,Real.log_inv]
    _ = _ := by rw [← sum_mul,show ∑ i, uniform s i = 1 from (uniform_law hs).2,one_mul]

lemma law.act_law {p : G → ℝ} (hp : law p) (i : Ω) : law (act p i) :=
  ⟨push_nn hp.1 _,(push_mass p _).trans hp.2⟩

lemma law.flat_act [IsPretransitive G Ω] {p : G → ℝ} (hp : law p)
    (e : ∀ x, p x = p 1) (i : Ω) : ent (act p i) = log (Nat.card Ω) := by
  apply (hp.act_law i).flat (act p i i)
  intro j
  obtain ⟨g,rfl⟩ := exists_smul_eq G i j
  simp only [act,push,sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
  have v : (g • x • i = g • i) ↔ x • i = i := (MulAction.toPerm g).injective.eq_iff
  simp only [Equiv.coe_mulLeft,mul_smul,v,e]

/-- Entropy of a finite simple group's action at a uniform input point. -/
theorem simple_action [IsSimpleGroup G] (Ω : Type*) [Fintype Ω] [MulAction G Ω]
    [IsPretransitive G Ω] (p : G → ℝ) (hp : law p) :
    ((Fintype.card Ω : ℝ) * log (Nat.card Ω)) * ent p ≤ log (Nat.card G) * obs Ω p := by
  let a := (Fintype.card Ω : ℝ) * log (Nat.card Ω)
  let b := log (Nat.card G)
  have hb : 0 ≤ b := log_nonneg (by exact_mod_cast (Nat.card_pos (α := G)))
  obtain ⟨q,hq⟩ := best_exists Ω a b G
  suffices score Ω a b q ≤ 0 from sub_nonpos.mp ((hq.top p hp).trans this)
  rcases hq.dichotomy hb with e|e
  · have v := hq.prob.support {1} (fun x hx => by
      by_contra h
      exact hx.ne' (e x h))
    simp only [Set.ncard_singleton,Nat.cast_one,log_one] at v
    have z := le_antisymm v hq.prob.nonneg
    rw [score,z,mul_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hb (sum_nonneg fun i _ => (hq.prob.act_law i).nonneg))
  · have d (i : Ω) := hq.prob.flat_act e i
    simp only [score,hq.prob.flat _ e,obs,d,sum_const,card_univ,nsmul_eq_mul,a,b]
    exact sub_nonpos.mpr (mul_comm _ _).le

lemma orbit_bound (H : Subgroup G) (i : Ω) :
    ent (act (uniform (H : Set G)) i) ≤ log (orbit H i).ncard := by
  apply ((uniform_law (show (H : Set G).Nonempty from ⟨1,H.one_mem⟩)).act_law i).support
  intro j hj
  by_contra hn
  have e : act (uniform (H : Set G)) i j = 0 := by
    apply sum_eq_zero
    intro x hx
    have nx : x ∉ H := fun u => hn ⟨⟨x,u⟩,(mem_filter.mp hx).2⟩
    simp [uniform,spike,nx]
  exact hj.ne' e

end PaperII.Entropy
