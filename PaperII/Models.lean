module

public import PaperII.Closed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

@[expose] public section

/-! Actual GL, SL and their quotients by the centre. -/
namespace PaperII.Families
open Matrix
set_option autoImplicit false
noncomputable section
variable {p f a b : ℕ} (F : Type) [Field F] [Finite F] [CharP F p]

theorem paired_models (hp : p.Prime) (hf : 1 ≤ f) (hq : Nat.card F = p^f)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1)
    {G : Type} [Group G] (B : Subgroup (Lin F (Idx a b))) (e : B ≃* G)
    (hB : B = ⊤ ∨ ∀ u : Lin F (Idx a b), u ∈ B ↔ u.val.det = 1)
    (hc : ∀ u : B, e u ∈ Subgroup.center G ↔ u.val ∈ Subgroup.center (Lin F (Idx a b))) :
    Four G p ∧ Four (G ⧸ Subgroup.center G) p := by
  constructor
  · exact ⟨hp,F,inferInstance,inferInstance,inferInstance,f,a,b,hf,hq,ha,hab,hb,B,e.toMonoidHom,e.surjective,hB,
      Or.inl ((MonoidHom.ker_eq_bot_iff _).mpr e.injective)⟩
  · let Z := Subgroup.center G
    refine ⟨hp,F,inferInstance,inferInstance,inferInstance,f,a,b,hf,hq,ha,hab,hb,B,(QuotientGroup.mk' Z).comp e.toMonoidHom,
      (QuotientGroup.mk'_surjective Z).comp e.surjective,hB,Or.inr ?_⟩
    intro u
    change e u ∈ (QuotientGroup.mk' Z).ker ↔ _
    rw [QuotientGroup.ker_mk']
    change e u ∈ Subgroup.center G ↔ _
    rw [hc,GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    simp only [Set.mem_range,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal,eq_comm]

theorem gl_pgl (hp : p.Prime) (hf : 1 ≤ f) (hq : Nat.card F = p^f)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) :
    let G := Matrix.GeneralLinearGroup (Idx a b) F
    Four G p ∧ Four (G ⧸ Subgroup.center G) p :=
  paired_models F hp hf hq ha hab hb ⊤ Subgroup.topEquiv (Or.inl rfl) (fun _ => Iff.rfl)

theorem sl_psl (hp : p.Prime) (hf : 1 ≤ f) (hq : Nat.card F = p^f)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) :
    let G := Matrix.SpecialLinearGroup (Idx a b) F
    Four G p ∧ Four (G ⧸ Subgroup.center G) p := by
  let e := (SpecialLinearGroup.toGLKerEquiv (n := Idx a b) (R := F)).symm
  refine paired_models F hp hf hq ha hab hb _ e (Or.inr ?_) ?_
  · intro u
    rw [MonoidHom.mem_ker,Units.ext_iff]
    rfl
  · intro u
    rw [← SpecialLinearGroup.toGL_mem_center_iff]
    have he : SpecialLinearGroup.toGL (e u) = u.val :=
      congrArg Subtype.val (SpecialLinearGroup.toGLKerEquiv.apply_symm_apply u)
    rw [he]

theorem split_dimension (d : ℕ) (hd : 2 ≤ d) :
    1 ≤ d/2 ∧ d/2 ≤ d-d/2 ∧ d-d/2 ≤ d/2+1 ∧
    Fintype.card (Idx (d/2) (d-d/2)) = d := by
  simp only [Idx,Fintype.card_sum,Fintype.card_fin]
  omega

end
end PaperII.Families
