module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

/-- Nilpotency class at most two, stated in the ambient group. -/
def TwoStep (F : Subgroup E) : Prop := ⁅F,F⁆ ≤ centralizer (F : Set E)

lemma normalJoin (F K : Subgroup E) [a : F.Normal] [b : K.Normal] : (F ⊔ K).Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_unique
  exact (le_inf (normalizer_eq_top_iff.mpr a).ge (normalizer_eq_top_iff.mpr b).ge).trans
    (inf_normalizer_le_normalizer_sup _ _)

lemma centralJoin (F K : Subgroup E) [F.Normal] [K.Normal] (hf : TwoStep F)
    (kf : K ≤ centralizer (F : Set E)) (comm : ⁅K,K⁆ ≤ F) : TwoStep (F ⊔ K) := by
  have ns := normalJoin F K
  have fk := le_centralizer_iff.mp kf
  have cc : ⁅F ⊔ K,F ⊔ K⁆ = ⁅F,F⁆ ⊔ ⁅K,K⁆ := by
    rw [commutator_sup_right,commutator_sup_left,commutator_sup_left,
      commutator_eq_bot_iff_le_centralizer.mpr fk,
      commutator_eq_bot_iff_le_centralizer.mpr kf,sup_bot_eq,bot_sup_eq]
  unfold TwoStep
  rw [cc,le_centralizer_iff]
  apply sup_le
  · exact le_centralizer_iff.mp
      (sup_le hf ((commutator_le_self K).trans kf))
  · exact le_centralizer_iff.mp
      (sup_le ((commutator_le_self F).trans fk) (comm.trans fk))

/-- A maximal normal subgroup of class at most two is self-centralizing
in a finite solvable group. -/
theorem outer (E : Type u) [Group E] [Finite E] [Group.IsSolvable E] :
    ∃ F : Subgroup E, F.Normal ∧ TwoStep F ∧ centralizer (F : Set E) ≤ F := by
  obtain ⟨F,⟨nf,hf⟩,mx⟩ := (Set.toFinite {B : Subgroup E | B.Normal ∧ TwoStep B}).exists_maximal
    ⟨⊥,inferInstanceAs (⊥ : Subgroup E).Normal,
      show TwoStep (⊥ : Subgroup E) by unfold TwoStep; rw [commutator_bot_left]; exact bot_le⟩
  refine ⟨F,nf,hf,?_⟩
  let C := centralizer (F : Set E)
  by_contra bad
  obtain ⟨K,⟨nk,kc,kn⟩,mn⟩ := (Set.toFinite
    {K : Subgroup E | K.Normal ∧ K ≤ C ∧ ¬ K ≤ F}).exists_minimal
    ⟨C,inferInstanceAs C.Normal,le_rfl,bad⟩
  have comm : ⁅K,K⁆ ≤ F := by
    by_contra no
    have lt := Group.IsSolvable.commutator_lt_of_ne_bot
      (show K ≠ ⊥ from fun e => kn (e.le.trans bot_le))
    exact lt.not_ge (mn ⟨inferInstance,lt.le.trans kc,no⟩ lt.le)
  exact kn (le_sup_right.trans
    (mx ⟨normalJoin F K,centralJoin F K hf kc comm⟩ le_sup_left))

lemma joinAbelian (A B : Subgroup E)
    (aa : A ≤ centralizer (A : Set E)) (bb : B ≤ centralizer (B : Set E))
    (ba : B ≤ centralizer (A : Set E)) :
    A ⊔ B ≤ centralizer ((A ⊔ B : Subgroup E) : Set E) :=
  sup_le (le_centralizer_iff.mp (sup_le aa ba))
    (le_centralizer_iff.mp (sup_le (le_centralizer_iff.mp ba) bb))

lemma inner (E : Type u) [Group E] [Finite E]
    (h : _root_.commutator E ≤ center E) :
    ∃ A : Subgroup E, A.Normal ∧ A ≤ centralizer (A : Set E) ∧ centralizer (A : Set E) ≤ A := by
  obtain ⟨A,⟨ca,aa⟩,mx⟩ := (Set.toFinite
    {A : Subgroup E | center E ≤ A ∧ A ≤ centralizer (A : Set E)}).exists_maximal
    ⟨center E,le_rfl,center_le_centralizer _⟩
  refine ⟨A,Normal.of_commutator_le E (h.trans ca),aa,?_⟩
  intro x hx
  let B := closure ({x} : Set E)
  have ba : B ≤ centralizer (A : Set E) := (closure_le _).mpr (Set.singleton_subset_iff.mpr hx)
  have bb : B ≤ centralizer (B : Set E) := by
    unfold B
    rw [centralizer_closure,closure_le,Set.singleton_subset_iff]
    exact mem_centralizer_singleton_iff.mpr (Commute.refl x)
  have eq : A ⊔ B ≤ A := mx ⟨ca.trans le_sup_left,joinAbelian A B aa bb ba⟩ le_sup_left
  exact eq (mem_sup_right (mem_closure_singleton_self x))

lemma twoStepInside {F : Subgroup E} (h : TwoStep F) :
    _root_.commutator F ≤ center F := by
  have im : (_root_.commutator F).map F.subtype ≤ centralizer (F : Set E) := by
    rw [_root_.commutator,Subgroup.map_commutator,Subgroup.map_top,subtype_range]
    exact h
  intro x hx
  apply mem_center_iff.mpr
  intro y
  exact Subtype.ext (mem_centralizer_iff.mp (im (mem_map.mpr ⟨x,hx,rfl⟩)) y y.property)

end PaperII.Power.Tower
