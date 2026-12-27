module

public import PaperII.Power.Integrated
public import PaperII.Power.GeometryProof
public import PaperII.Power.Literal

@[expose] public section

namespace PaperII.Power
universe v

theorem descriptions (b : ℕ) : Descriptions.{v} b :=
  descriptions_of_geometry b geometric_input

theorem descriptions_unit : Descriptions.{v} unitCost :=
  descriptions unitCost

theorem simultaneous_prescriptions_of_pair_only
    (pair : Tower.PairGeneration.{v}) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_pair pair descriptions_unit

theorem two_primes_of_pair_only
    (pair : Tower.PairGeneration.{v}) : TwoPrimes.{v} :=
  two_primes_of_pair pair descriptions_unit

theorem simultaneous_prescriptions_of_exceptional_only
    (pair : Tower.ExceptionalPairs.{v}) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_exceptional pair descriptions_unit

theorem two_primes_of_exceptional_only
    (pair : Tower.ExceptionalPairs.{v}) : TwoPrimes.{v} :=
  two_primes_of_exceptional pair descriptions_unit

end PaperII.Power
