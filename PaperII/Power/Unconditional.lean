module

public import PaperII.Power.GenerationBounds
public import PaperII.Power.EntropyFund

@[expose] public section

/-! The structure input is discharged here, in the same universe as the group. -/
noncomputable section
open Finset
open scoped Classical
namespace PaperII.Power
universe v

theorem two_primes : TwoPrimes.{v} :=
  two_primes_of_residual Flex.entropy_residual

theorem simultaneous_prescriptions : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_residual Flex.entropy_residual

theorem simultaneous_literal :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) :=
  literal_of_residual Flex.entropy_residual

end PaperII.Power
