module

public import PaperII.Entropy.Action
public import Mathlib.GroupTheory.Sylow

@[expose] public section

noncomputable section
open Finset Real MulAction Subgroup
open scoped Classical
namespace PaperII.Entropy
variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

def joinOne (H : Subgroup G) (x : G) := H ⊔ closure {x}

omit [Finite G] [IsSimpleGroup G] in
lemma sub_join (H : Subgroup G) (x : G) : H ≤ joinOne H x := le_sup_left

omit [IsSimpleGroup G] in
lemma orbit_le (H : Subgroup G) (x : G) :
    (orbit H (x • ((1 : G) : G ⧸ H))).ncard ≤ H.relIndex (joinOne H x) := by
  let J := joinOne H x
  have sub : orbit H (x • ((1 : G) : G ⧸ H)) ⊆ orbit J ((1 : G) : G ⧸ H) := by
    rintro _ ⟨y,rfl⟩
    have hx : x ∈ J := mem_sup_right (mem_closure_singleton_self x)
    exact ⟨⟨(y:G)*x, J.mul_mem (sub_join H x y.property) hx⟩,mul_smul (y:G) x ((1:G) : G ⧸ H)⟩
  apply (Set.ncard_le_ncard sub).trans_eq
  rw [← index_stabilizer, ← stabilizer_subgroupOf, stabilizer_quotient]
  rfl

lemma growth (H : Subgroup G) :
    ∃ x : G, log (Nat.card H) * log H.index ≤
      log (Nat.card G) * log (H.relIndex (joinOne H x)) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (G ⧸ H)
  let Ω := G ⧸ H
  have hne : (H : Set G).Nonempty := ⟨1,H.one_mem⟩
  have lo := simple_action Ω _ (uniform_law hne)
  rw [uniform_ent hne,← Nat.card_coe_set_eq] at lo
  change (Fintype.card Ω : ℝ) * log H.index * log (Nat.card H) ≤
    log (Nat.card G) * obs Ω (uniform (H : Set G)) at lo
  have av : ∑ _i : Ω, log (Nat.card H) * log H.index ≤
      ∑ i : Ω, log (Nat.card G) * ent (act (uniform (H : Set G)) i) := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum, mul_comm (log (Nat.card H)), ← mul_assoc]
    exact lo
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty av
  obtain ⟨x,hx⟩ := exists_smul_eq G ((1 : G) : G ⧸ H) i
  refine ⟨x,hi.trans (mul_le_mul_of_nonneg_left ((orbit_bound H i).trans ?_)
    (log_nonneg (by exact_mod_cast (Nat.card_pos (α := G)))))⟩
  rw [← hx]
  have hpos : 0 < (orbit H (x • ((1 : G) : G ⧸ H))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x • ((1:G) : G ⧸ H),mem_orbit_self _⟩
  exact log_le_log (by exact_mod_cast hpos) (by exact_mod_cast orbit_le H x)

omit [IsSimpleGroup G] in
lemma split_log (H : Subgroup G) :
    log (Nat.card H) + log H.index = log (Nat.card G) := by
  have a : 0 < H.index := H.index_pos
  have b : 0 < Nat.card H := Nat.card_pos
  rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,card_mul_index]

omit [IsSimpleGroup G] in
lemma idx_nn (H : Subgroup G) : 0 ≤ log H.index :=
  log_nonneg (by exact_mod_cast H.index_pos)

omit [IsSimpleGroup G] in
lemma card_nn (H : Subgroup G) : 0 ≤ log (Nat.card H) :=
  log_nonneg (by exact_mod_cast (Nat.card_pos (α := H)))

lemma double_ratio (H : Subgroup G) :
    ∃ x : G, 2 * log (Nat.card H) * log (joinOne H x).index ≤
        log (Nat.card (joinOne H x)) * log H.index := by
  obtain ⟨x,hx⟩ := growth H
  refine ⟨x,?_⟩
  let J := joinOne H x
  have e : log (H.relIndex J) + log J.index = log H.index := by
    have a : 0 < H.relIndex J := (H.subgroupOf J).index_pos
    have b := J.index_pos
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,relIndex_mul_index (sub_join H x)]
  change _ ≤ log (Nat.card G) * log (H.relIndex J) at hx
  rw [← split_log H,show log (H.relIndex J) = _ from eq_sub_of_add_eq e] at hx
  have d : log (Nat.card J) = log (Nat.card H) + log H.index - log J.index := by
    linarith only [split_log H,split_log J]
  change 2 * log (Nat.card H) * log J.index ≤ log (Nat.card J) * log H.index
  rw [d]
  have r : log J.index ≤ log H.index := log_le_log
    (by exact_mod_cast J.index_pos) (Nat.cast_le.mpr (Nat.le_of_dvd H.index_pos (index_dvd_of_le (sub_join H x))))
  nlinarith only [hx,mul_nonneg (card_nn H) (sub_nonneg.mpr r),
    mul_nonneg (idx_nn H) (sub_nonneg.mpr r)]

end PaperII.Entropy
