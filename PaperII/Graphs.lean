module

public import PaperII.Closed
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-! Link the inverse-orbit formulation to both SimpleGraph numbers. -/
namespace PaperII.Families
open PaperII.IID
set_option autoImplicit false
noncomputable section
variable {G : Type} [Group G]

/-- The difference of distinct vertices is a valid input for a colour. -/
theorem difference_nonidentity {x y : G} (h : x ≠ y) : x⁻¹ * y ≠ 1 :=
  fun e => h (inv_mul_eq_one.mp e)

/-- Distinct vertices of the Cayley graph have an edge exactly for a true difference bit. -/
abbrev cayleyAdj (c : Colouring G) (x y : G) : Prop :=
  ∃ h : x ≠ y, c.val ⟨x⁻¹*y,difference_nonidentity h⟩ = true

/-- Taking inverses preserves the bit, hence adjacency is symmetric. -/
theorem cayleyAdj_symm (c : Colouring G) : Std.Symm (cayleyAdj c) := by
  constructor
  rintro x y ⟨h,hc⟩
  refine ⟨Ne.symm h,?_⟩
  rw [c.property] at hc
  simpa only [_root_.mul_inv_rev,inv_inv] using hc

/-- A loop would give a witness that its endpoint differs from itself. -/
theorem cayleyAdj_irrefl (c : Colouring G) : Std.Irrefl (cayleyAdj c) :=
  ⟨fun _ h => (Exists.choose h) rfl⟩

/-- Simple graph with adjacency given by the chosen nonidentity differences. -/
def cayley (c : Colouring G) : SimpleGraph G where
  Adj := cayleyAdj c
  symm := cayleyAdj_symm c
  loopless := cayleyAdj_irrefl c

theorem bad_iff_graph (c : Colouring G) (A : Finset G) :
    Bad c A ↔ (cayley c).IsClique A ∨ (cayley c).IsIndepSet A := by
  constructor
  · rintro ⟨b,h⟩
    cases b with
    | true => exact Or.inl (fun x hx y hy e => ⟨e,h x hx y hy e⟩)
    | false =>
      right
      rintro x hx y hy e ⟨_,hc⟩
      exact Bool.false_ne_true ((h x hx y hy e).symm.trans hc)
  · rintro (h|h)
    · exact ⟨true,fun _ hx _ hy e => (h hx hy e).choose_spec⟩
    · exact ⟨false,fun _ hx _ hy e => Bool.eq_false_iff.mpr
        (fun z => h hx hy e ⟨e,z⟩)⟩

theorem maxBad_graph [Finite G] (c : Colouring G) :
    maxBad c = max (cayley c).cliqueNum (cayley c).indepNum := by
  apply le_antisymm
  · obtain ⟨A,hA,h⟩ := max_attained c
    rw [hA]
    rcases (bad_iff_graph c A).mp h with h|h
    · exact h.card_le_cliqueNum.trans (le_max_left _ _)
    · exact h.card_le_indepNum.trans (le_max_right _ _)
  · obtain ⟨A,hA⟩ := (cayley c).exists_isNClique_cliqueNum
    obtain ⟨B,hB⟩ := (cayley c).exists_isNIndepSet_indepNum
    apply max_le
    · exact hA.card_eq.ge.trans (le_maxBad c A ((bad_iff_graph c A).mpr (Or.inl hA.isClique)))
    · exact hB.card_eq.ge.trans (le_maxBad c B ((bad_iff_graph c B).mpr (Or.inr hB.isIndepSet)))

theorem question12_6_graph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ c : Colouring (Tower n),
      ((cayley c).cliqueNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) ∧
      ((cayley c).indepNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) := by
  obtain ⟨C,hC,h⟩ := question12_6
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨c,hc⟩ := h n hn
  obtain ⟨A,hA,ha⟩ := max_attained c
  have bound := hc A ha
  rw [← hA,maxBad_graph,Nat.cast_max] at bound
  exact ⟨c,max_le_iff.mp bound⟩

end
end PaperII.Families
