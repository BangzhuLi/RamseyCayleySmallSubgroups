module

public import PaperII.Entropy.Mass
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-! The action entropy inequality. Slice by the value z of a product XY.
Only the second factor, Y, is retained within each slice. -/
noncomputable section
open Finset Real
open scoped Classical
namespace PaperII.Entropy
variable {G Ω : Type*} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]

def row (p q : G → ℝ) (z y : G) := p (z*y⁻¹)*q y
def conv (p q : G → ℝ) (z : G) := mass (row p q z)
def act (p : G → ℝ) (i : Ω) := push p fun x => x • i
def obs (Ω : Type*) [Fintype Ω] [MulAction G Ω] (p : G → ℝ) := ∑ i : Ω, ent (act p i)

variable {p q : G → ℝ}

omit [Fintype G] in
lemma row_nn (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (z y : G) :
    0 ≤ row p q z y := mul_nonneg (hp _) (hq _)

lemma translate (u : G → ℝ) (t : G) : ∑ x, u (x*t) = ∑ x, u x :=
  Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun _ => rfl)

lemma conv_law (hp : law p) (hq : law q) : law (conv p q) := by
  refine ⟨fun z => mass_nn (row_nn hp.1 hq.1 z),?_⟩
  simp only [conv,mass,row]
  rw [sum_comm]
  simp_rw [← sum_mul, translate, show ∑ x, p x = 1 from hp.2, one_mul]
  exact hq.2

lemma chain (hp : law p) (hq : law q) :
    ent (conv p q) + ∑ z, ent (row p q z) = ent p + ent q := by
  simp only [ent,(conv_law hp hq).2,hp.2,hq.2,h_one,sub_zero,sum_sub_distrib]
  have e : ∑ z, h (mass (row p q z)) = raw (conv p q) := rfl
  rw [e,add_sub_cancel]
  simp only [raw,row,h_mul,sum_add_distrib]
  rw [sum_comm, sum_comm (f := fun z y => q y * h (p (z*y⁻¹)))]
  have d (y : G) : ∑ z, h (p (z*y⁻¹)) = ∑ x, h (p x) := translate (fun x => h (p x)) _
  simp only [← sum_mul, ← mul_sum, d,translate, show ∑ x, p x = 1 from hp.2,
    show ∑ x, q x = 1 from hq.2,one_mul]
  exact add_comm _ _

lemma sum_act (p : G → ℝ) (i : Ω) (f : Ω → ℝ) :
    ∑ j, act p i j * f j = ∑ y, p y * f (y • i) := by
  unfold act push
  rw [← sum_fiberwise univ (fun y : G => y • i) (fun y => p y * f (y • i))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

omit [Fintype Ω] in
lemma aggregate (p q : G → ℝ) (i k j : Ω) :
    ∑ z ∈ univ with z • i = k, act (row p q z) i j = act q i j * act p j k := by
  unfold act push row
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_mul,mul_comm]
  congr 1
  simp only [sum_filter]
  refine Fintype.sum_equiv (Equiv.mulRight y⁻¹) _ _ fun z => ?_
  have e : y • i = j := (mem_filter.mp hy).2
  simp [← e,mul_smul]

lemma mapped (hp : law p) (hq : law q) (i : Ω) :
    ent (act (conv p q) i) + ∑ z, ent (act (row p q z) i) ≤
      ent (act q i) + ∑ y, q y * ent (act p (y • i)) := by
  have b := push_mix (fun z => act (row p q z) i)
    (fun z => push_nn (row_nn hp.1 hq.1 z) _) (fun z : G => z • i)
  simp only [aggregate] at b
  refine (add_le_add_right b _).trans_eq ?_
  have m (k : Ω) : mass (fun j => act q i j * act p j k) = act (conv p q) i k := by
    unfold mass
    simp_rw [← aggregate p q i k]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact push_mass (row p q z) (fun x => x • i)
  have r (f : G → ℝ) (hf : law f) (j : Ω) : ent (act f j) = raw (act f j) := by
    rw [ent,show mass (act f j) = mass f from push_mass f _,hf.2,h_one,sub_zero]
  simp_rw [r _ (conv_law hp hq),r q hq,r p hp,ent,m,sum_sub_distrib]
  rw [show ∑ k, h (act (conv p q) i k) = raw (act (conv p q) i) from rfl,add_sub_cancel]
  unfold raw
  rw [sum_comm, ← sum_act q i (fun j => ∑ x, h (act p j x)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [h_mul,sum_add_distrib,← mul_sum,← sum_mul]
  rw [show ∑ k, act p j k = 1 from (push_mass p _).trans hp.2,one_mul,add_comm]

lemma obs_chain (Ω : Type*) [Fintype Ω] [MulAction G Ω] (hp : law p) (hq : law q) :
    obs Ω (conv p q) + ∑ z, obs Ω (row p q z) ≤ obs Ω p + obs Ω q := by
  have e := sum_le_sum (s := univ) (fun (i : Ω) _ => mapped hp hq i)
  rw [sum_add_distrib,sum_add_distrib,sum_comm (f := fun (i : Ω) z => ent (act (row p q z) i)),
      sum_comm (f := fun (i : Ω) (y : G) => q y * ent (act p (y • i)))] at e
  have a (y : G) : ∑ i : Ω, ent (act p (y • i)) = obs Ω p :=
    Fintype.sum_equiv (MulAction.toPerm y) _ (fun i => ent (act p i)) (fun _ => rfl)
  simp_rw [← mul_sum,a,← sum_mul,show ∑ y, q y = 1 from hq.2,one_mul] at e
  exact e.trans_eq (add_comm _ _)

end PaperII.Entropy
