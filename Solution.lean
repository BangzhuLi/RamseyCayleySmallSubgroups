module

public import AlonIIDefinitions
public import Complete

/-!
# Correspondence with the release proofs

Each public statement below has its original quantifiers. The imported
proofs use the PaperII namespace. Lean checks the conversions between
the two sets of definitions. For a matching the three fields, including
maximality, are passed to the original structure without alteration.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace AlonII.Power
open Finset
open scoped Classical
universe v

/-- Theorem 1. Existence with a correction involving only primes two and three. -/
theorem two_primes : TwoPrimes.{v} := by
  exact PaperII.Power.two_primes.{v}

end AlonII.Power

namespace AlonII.IID

/-- Theorem 2. The uniform inverse-orbit model satisfies the advertised tail estimate. -/
theorem independent_bits_real : RealStatement := by
  exact PaperII.IID.independent_bits_real

end AlonII.IID

namespace AlonII.Families
open AlonII.IID

/-- Theorem 3. The rank condition is necessary and sufficient along abelian families of growing order. -/
theorem abelian_iff (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : RealWhp G ↔ RankBound G := by
  exact PaperII.Families.abelian_iff G grow

end AlonII.Families

namespace AlonII.Families
open AlonII.IID

/-- Theorem 4. In the four linear families the criterion is the positive lower limit of the logarithmic ratio. -/
theorem linear_iff (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p := by
  exact PaperII.Families.linear_iff G p four grow

end AlonII.Families

namespace AlonII.Families
open AlonII.IID

/-- Corollary 1. The tower in Question 12.6 has a Cayley graph with both graph numbers bounded by one constant times log₂ of the order. -/
theorem question12_6_graph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ c : Colouring (Tower n),
      ((cayley c).cliqueNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) ∧
      ((cayley c).indepNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) := by
  exact PaperII.Families.question12_6_graph

end AlonII.Families

namespace AlonII.Power
open Finset
open scoped Classical
universe v

/-- Proposition 1. Upper bound on the fraction of bit assignments that fail the simultaneous recolouring guarantee for a given matching. -/
theorem simultaneous_literal :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) := by
  obtain ⟨C₀, hC₀, u, hu, h⟩ := PaperII.Power.simultaneous_literal.{v}
  refine ⟨C₀, hC₀, u, hu, ?_⟩
  intro C hC
  obtain ⟨N₀, hN⟩ := h C hC
  refine ⟨N₀, ?_⟩
  intro G instG instF h₂ hsize M
  let M' : PaperII.Power.Matching G := ⟨M.S, M.valid, M.maximal⟩
  exact hN G h₂ hsize M'

end AlonII.Power

