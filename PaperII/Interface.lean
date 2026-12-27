module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Paper II §3. Save as PaperII/Interface.lean. The result module is
PaperII.IID, with theorem PaperII.IID.independent_bits : IndependentBits.
This file declares the target, without assuming an inhabitant of it.
The natural exponent suffices by rounding any fixed real b up. -/
namespace PaperII.IID
set_option autoImplicit false

/-- Inversion takes a nonidentity group element to a nonidentity element. -/
theorem orbitInverseNe {G : Type} [Group G] (g : {x : G // x ≠ 1}) :
    g.val⁻¹ ≠ 1 := inv_ne_one.mpr g.property

/-- Distinct vertices have a nonidentity difference. -/
theorem orbitDiffNe {G : Type} [Group G] (x y : G) (h : x ≠ y) :
    x⁻¹ * y ≠ 1 := fun e => h (inv_mul_eq_one.mp e)

abbrev Colouring (G : Type) [Group G] :=
  {f : {g : G // g ≠ 1} → Bool //
    ∀ g, f g = f ⟨g.val⁻¹, orbitInverseNe g⟩}

def Bad {G : Type} [Group G] (c : Colouring G) (A : Finset G) : Prop :=
  ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y,
    c.val ⟨x⁻¹ * y, orbitDiffNe x y h⟩ = b

def Event {G : Type} [Group G] (m : ℕ) (c : Colouring G) : Prop :=
  ∃ A : Finset G, m ≤ A.card ∧ Bad c A

noncomputable def small (G : Type) [Group G] [Finite G] : ℕ :=
  Nat.card {H : Subgroup G // Nat.card H ≤ Nat.log 2 (Nat.card G)}

def Tail (G : Type) [Group G] [Finite G] (m : ℕ) : Prop :=
  Nat.card {c : Colouring G // Event m c} * 2^(m/8) ≤
    4 * (m+3) * Nat.card (Colouring G)

def IndependentBits : Prop :=
  ∀ b : ℕ, ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ (G : Type)
    [Group G] [Finite G], 2 ≤ Nat.card G → N₀ ≤ Nat.card G →
    small G ≤ Nat.card G ^ b → Tail G (C * Nat.log 2 (Nat.card G))

end PaperII.IID
