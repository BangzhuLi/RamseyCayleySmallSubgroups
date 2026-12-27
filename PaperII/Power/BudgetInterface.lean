module

public import PaperII.Power.Assembly

@[expose] public section

/-!
Paper II, Lean R02 B03. Save as PaperII/Power/BudgetInterface.lean.
Only R01 B01 v1 is needed for this interface. No total bill, subgroup
encoding cost, choice of u or probability estimate occurs in these inputs.
width x = Nat.log 2 x + 1. Take B before K. A,a,d may depend on K.
The small table is per subgroup. The public parameter l counts seeds only.
-/
noncomputable section
open Finset
namespace PaperII.Power
universe v

def boundary (K n : ℕ) : ℕ := K * width n
def pieceLimit (a d j : ℕ) : ℕ := 2 ^ (a * width j ^ d)

def smallLimit (N n A a d j : ℕ) : ℕ :=
  N ^ (A*j) * 2 ^ (A*(1 + pieceLimit a d j + j)*width n)

def largeLimit (N n B j : ℕ) : ℕ :=
  N ^ (B*(j+width n)) * 2 ^ (B*n*width n)

structure SeedBounds (N n K B A a d : ℕ) (z l : ℕ → ℕ) : Prop where
  small : ∀ j ∈ Icc 1 n, j ≤ boundary K n →
    z j ≤ n^A ∧ l j ≤ smallLimit N n A a d j
  large : ∀ j ∈ Icc 1 n, boundary K n < j →
    z j ≤ 2*n ∧ l j ≤ largeLimit N n B j

def GeometricInput : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, 1 ≤ K → ∃ A a d n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∃ z l : ℕ → ℕ, Nonempty (Geometry G n (boundary K n) z l) ∧
      SeedBounds (Fintype.card G) n K B A a d z l

/-- For a proof by separate layer constructors one may always use these caps. -/
def seedSize (n K A j : ℕ) := if j ≤ boundary K n then n^A else 2*n
def seedCount (N n K B A a d j : ℕ) :=
  if j ≤ boundary K n then smallLimit N n A a d j else largeLimit N n B j

theorem canonical_bounds (N n K B A a d : ℕ) :
    SeedBounds N n K B A a d (seedSize n K A) (seedCount N n K B A a d) := by
  constructor
  · intro j _ hj
    simp only [seedSize,seedCount,ite_eq_left hj,le_refl,and_self]
  · intro j _ hj
    simp only [seedSize,seedCount,ite_eq_right (not_le.mpr hj),le_refl,and_self]

theorem input_of_canonical
    (h : ∃ B : ℕ, ∀ K : ℕ, 1 ≤ K → ∃ A a d n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      Nonempty (Geometry G n (boundary K n) (seedSize n K A)
        (seedCount (Fintype.card G) n K B A a d))) : GeometricInput.{v} := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun K hK => ?_⟩
  obtain ⟨A,a,d,n₀,hg⟩ := hB K hK
  exact ⟨A,a,d,n₀,fun n hn G _ _ hG => ⟨_,_,hg n hn G hG,canonical_bounds ..⟩⟩

end PaperII.Power
