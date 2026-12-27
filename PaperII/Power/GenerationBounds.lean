module

public import PaperII.Power.AlignSylow
public import PaperII.Power.SectionJoined

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace PaperII.Power
universe v

theorem residual_of_exceptional (h : Tower.ExceptionalPairs.{v}) : Flex.Residual.{v} := by
  obtain ⟨a,r⟩ := input_of_remaining (Tower.exceptionalImpliesRemaining h)
  exact ⟨a,fun S _ _ _ v => r S v.1⟩

theorem two_primes_of_residual (h : Flex.Residual.{v}) : TwoPrimes.{v} :=
  two_primes_of_sections (Flex.getRest h)

theorem simultaneous_prescriptions_of_residual (h : Flex.Residual.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_sections (Flex.getRest h)

theorem literal_of_residual (h : Flex.Residual.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) :=
  literal_of_sections (Flex.getRest h)

theorem two_primes_of_join_bound (h : Flex.JoinBound.{v}) : TwoPrimes.{v} :=
  two_primes_of_residual (Flex.residual_of_join h)

theorem simultaneous_prescriptions_of_join_bound (h : Flex.JoinBound.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_residual (Flex.residual_of_join h)

end PaperII.Power
