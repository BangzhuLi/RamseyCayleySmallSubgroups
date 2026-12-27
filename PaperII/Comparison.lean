module

public import PaperII.Results
public import PaperII.Power.Interface

@[expose] public section

/-! Compare maxima pointwise. This file never changes the law of a colouring. -/
namespace PaperII.Comparison
open Finset
open scoped Classical
noncomputable section
variable {G : Type} [Group G]

def restrict (c : G → Bool) (h : Power.Symm c) : IID.Colouring G :=
  ⟨fun g => c g.val,fun g => (h g.val).symm⟩

theorem same_bad {c : G → Bool} (h : Power.Symm c) (A : Finset G) :
    Power.Bad c A ↔ IID.Bad (restrict c h) A := by
  constructor
  · rintro ⟨i,t⟩
    exact ⟨i,fun x hx y hy he => t _ ⟨x,hx,y,hy,rfl⟩ (fun e => he (inv_mul_eq_one.mp e))⟩
  · rintro ⟨i,t⟩
    refine ⟨i,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩ hne
    exact t x hx y hy (fun e => hne (inv_mul_eq_one.mpr e))

theorem iid_maximum_graph [Finite G] (c : IID.Colouring G) :
    IID.maximum c = max (Families.cayley c).cliqueNum (Families.cayley c).indepNum :=
  Families.maxBad_graph c

theorem power_maximum_graph [Fintype G] {c : G → Bool} (h : Power.Symm c) :
    Power.maximum c = max (Families.cayley (restrict c h)).cliqueNum
      (Families.cayley (restrict c h)).indepNum := by
  rw [← Families.maxBad_graph]
  apply le_antisymm
  · exact Power.maximumOn_le_iff.mpr fun A _ b =>
      Families.le_maxBad _ _ ((same_bad h A).mp b)
  · obtain ⟨A,eq,b⟩ := Families.max_attained (restrict c h)
    rw [eq]
    exact Power.maximumOn_le_iff.mp (le_refl (Power.maximum c)) A
      (fun _ _ => Subgroup.mem_top _) ((same_bad h A).mpr b)

theorem exceeds_graph [Finite G] (c : IID.Colouring G) (C : ℝ) :
    Families.Exceeds C c ↔ C * Real.logb 2 (Nat.card G) <
      (max (Families.cayley c).cliqueNum (Families.cayley c).indepNum : ℕ) := by
  rw [Families.exceeds_iff_max,Families.maxBad_graph]
  rfl

end
end PaperII.Comparison
