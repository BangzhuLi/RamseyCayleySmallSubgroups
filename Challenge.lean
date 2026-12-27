module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public noncomputable section

/-!
# Ramsey Cayley graphs and the structure of small subgroups

The power-pair model couples selected bits. The independent model uses
the uniform law on all inverse-invariant colourings of the punctured group.
The six claims below use only Mathlib and the definitions on this page.
-/

set_option autoImplicit false

namespace PaperII.Power
open scoped Classical
open Finset
universe v

section
variable {G : Type*} [Group G]

/-- Nonidentity elements whose order is coprime to six. -/
def Active (g : G) : Prop := g ≠ 1 ∧ (orderOf g).Coprime 6
/-- The inversion orbit of g, including singleton orbits. -/
def orb (g : G) : Finset G := {g,g⁻¹}
/-- Square every element of the given orbit. -/
def sq (v : Finset G) := v.image (fun g => g ^ 2)
/-- An inversion orbit of an active element. -/
def Live (v : Finset G) : Prop := ∃ g, Active g ∧ orb g = v
/-- A family of active orbits containing no orbit with its square. -/
def Packing (S : Finset (Finset G)) : Prop := ∀ v ∈ S, Live v ∧ sq v ∉ S
/-- An inclusion-maximal family of disjoint orbit-to-square pairs. -/
structure Matching (G : Type*) [Group G] where
  S : Finset (Finset G)
  valid : Packing S
  maximal : ∀ v, Live v → v ∉ S → ¬ Packing (insert v S)

variable [Fintype G]
variable (M : Matching G)
/-- Use the squared orbit as the common bit index on a matched pair. -/
def key (v : Finset G) := if v ∈ M.S then sq v else v
/-- The distinct bit indices of all nonidentity elements. -/
def coords : Finset (Finset G) := ((univ : Finset G).erase 1).image (fun g => key M (orb g))
/-- One Boolean assignment to the free coordinates of a matching. -/
abbrev Bits := ↥(coords M) → Bool
/-- Look up a coordinate, using false outside the index set. -/
def bit (w : Bits M) (i : Finset G) := if h : i ∈ coords M then w ⟨i,h⟩ else false
/-- Complement the common bit on the source of each matched pair. -/
def paint (w : Bits M) (v : Finset G) :=
  if v ∈ M.S then !(bit M w (key M v)) else bit M w (key M v)
/-- The resulting colouring of group elements, constant on inverse pairs. -/
def colour (w : Bits M) (g : G) := paint M w (orb g)
/-- Inversion invariance. -/
def Symm (c : G → Bool) := ∀ g, c g⁻¹ = c g
/-- Membership in the difference set of A. -/
def Diff (A : Finset G) (g : G) := ∃ x ∈ A, ∃ y ∈ A, x⁻¹*y = g
/-- All nonidentity differences of A receive one colour. -/
def Bad (c : G → Bool) (A : Finset G) :=
  ∃ i : Bool, ∀ g, Diff A g → g ≠ 1 → c g = i
/-- Replace c by p on H and leave the other colours alone. -/
def patch (H : Subgroup G) (c p : G → Bool) (g : G) :=
  if g ∈ H then p g else c g
/-- Largest cardinality of a monochromatic subset of H. -/
def maximumOn (H : Subgroup G) (c : G → Bool) : ℕ :=
  (univ.filter fun A : Finset G => (∀ g ∈ A, g ∈ H) ∧ Bad c A).sup card
/-- Largest monochromatic cardinality in the whole group. -/
def maximum (c : G → Bool) := maximumOn ⊤ c
/-- The elements other than the group identity. -/
abbrev Punctured (K : Type*) [Group K] := {x : K // x ≠ 1}
/-- Assign false to the identity to extend a prescription. -/
def fill {K : Type*} [Group K] (p : Punctured K → Bool) (x : K) :=
  if h : x ≠ 1 then p ⟨x,h⟩ else false
/-- Extend a prescription from the punctured subgroup by false. -/
def onSubgroup (H : Subgroup G) (p : Punctured H → Bool) (x : G) :=
  if h : x ∈ H then fill p ⟨x,h⟩ else false
end

/-- Base-two logarithm of the group order. -/
def L (G : Type v) [Fintype G] := Real.logb 2 (Fintype.card G)
/-- Subgroups of p-power order at most the logarithmic size bound. -/
abbrev Small (G : Type v) [Group G] [Fintype G] (p : ℕ) :=
  {P : Subgroup G // (Nat.card P : ℝ) ≤ L G ∧ ∃ a : ℕ, Nat.card P = p^a}
/-- Count these small p-subgroups, including the trivial subgroup when eligible. -/
def s (G : Type v) [Group G] [Fintype G] (p : ℕ) := Nat.card (Small G p)
/-- Logarithmic order plus the logarithm of the product of the two subgroup counts. -/
def scale (G : Type v) [Group G] [Fintype G] :=
  L G + Real.logb 2 ((s G 2 * s G 3 : ℕ) : ℝ)
/-- One constant bounds the largest monochromatic size in a suitable symmetric colouring of every nontrivial finite group. -/
def TwoPrimes : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∃ c : G → Bool, Symm c ∧ (maximum c : ℝ) ≤ K * scale G

/-- Theorem 1. Existence with a correction involving only primes two and three. -/
theorem two_primes : TwoPrimes.{v} := by
  sorry

section
variable {G : Type v} [Group G] [Fintype G]
/-- Inversion preserves the punctured subgroup used for a prescription. -/
theorem prescriptionInverseNe (H : Subgroup G) (x : Punctured H) :
    x.val⁻¹ ≠ 1 := inv_ne_one.mpr x.property

/-- A bound for the original colouring and, simultaneously, for every allowed subgroup and every symmetric prescription on its nonidentity elements. -/
def LiteralSuccess (c : G → Bool) (n : ℕ) :=
  Symm c ∧ maximum c < 2*n ∧
  ∀ H : Subgroup G, (∃ a b : ℕ, Nat.card H = 2^a*3^b) →
    ∀ p : Punctured H → Bool, (∀ x : Punctured H, p ⟨x.val⁻¹,prescriptionInverseNe H x⟩ = p x) →
    Symm (patch H c (onSubgroup H p)) ∧
    maximum (patch H c (onSubgroup H p)) < max (3*n) (maximum (fill p)+n)
end

/-- Proposition 1. Upper bound on the fraction of bit assignments that fail the simultaneous recolouring guarantee for a given matching. -/
theorem simultaneous_literal :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) := by
  sorry

end PaperII.Power

namespace PaperII.IID
open scoped Classical

/-- Inversion takes a nonidentity group element to a nonidentity element. -/
theorem orbitInverseNe {G : Type} [Group G] (g : {x : G // x ≠ 1}) :
    g.val⁻¹ ≠ 1 := inv_ne_one.mpr g.property

/-- Distinct vertices have a nonidentity difference. -/
theorem orbitDiffNe {G : Type} [Group G] (x y : G) (h : x ≠ y) :
    x⁻¹ * y ≠ 1 := fun e => h (inv_mul_eq_one.mp e)

/-- Inversion-invariant assignments of one bit to each nonidentity element. -/
abbrev Colouring (G : Type) [Group G] :=
  {f : {g : G // g ≠ 1} → Bool //
    ∀ g, f g = f ⟨g.val⁻¹, orbitInverseNe g⟩}
/-- A set whose distinct ordered pairs all have the same difference colour. -/
def Bad {G : Type} [Group G] (c : Colouring G) (A : Finset G) : Prop :=
  ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y,
    c.val ⟨x⁻¹ * y, orbitDiffNe x y h⟩ = b
section
variable {G : Type} [Group G] [Finite G]
/-- All monochromatic finite sets. -/
def goodSets (c : Colouring G) : Finset (Finset G) :=
  let _ := Fintype.ofFinite G
  Finset.univ.filter (Bad c)
/-- The largest size of a monochromatic set in a given sample. -/
def maximum (c : Colouring G) : ℕ := (goodSets c).sup Finset.card
end

/-- Fraction of all assignments whose maximum is at least m. -/
def prob (G : Type) [Group G] [Finite G] (m : ℕ) : ℝ :=
  (Nat.card {c : Colouring G // m ≤ maximum c} : ℝ) / Nat.card (Colouring G)
/-- Number of subgroups of order at most the real logarithmic cutoff. -/
def smallReal (G : Type) [Group G] [Finite G] : ℕ :=
  Nat.card {H : Subgroup G // (Nat.card H : ℝ) ≤ Real.logb 2 (Nat.card G)}
/-- Uniform exponential tail given a fixed polynomial bound on the small-subgroup count. -/
def RealStatement : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ (G : Type)
    [Group G] [Finite G], 2 ≤ Nat.card G → N₀ ≤ Nat.card G →
    (smallReal G : ℝ) ≤ (Nat.card G : ℝ)^b →
    let m := C * ⌊Real.logb 2 (Nat.card G)⌋₊
    prob G m ≤ 4 * ((m:ℝ)+3) * (2:ℝ)^(-((m/8:ℕ):ℝ))

/-- Theorem 2. The uniform inverse-orbit model satisfies the advertised tail estimate. -/
theorem independent_bits_real : RealStatement := by
  sorry

end PaperII.IID

namespace PaperII.Families
open PaperII.IID
/-- Real logarithm to base two. -/
def L (n : ℕ) := Real.logb 2 n
/-- Eventually the generator rank is bounded by a constant times L divided by log₂ L. -/
def RankBound (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)] : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ j : ℕ, ∀ i ≥ j, (Group.rank (G i) : ℝ) ≤
    K * (L (Nat.card (G i)) / Real.logb 2 (L (Nat.card (G i))))
/-- The group orders tend to infinity. -/
def Grows (G : ℕ → Type) [∀ i, Finite (G i)] : Prop :=
  ∀ R : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, R ≤ Nat.card (G i)
/-- There is a monochromatic set of size strictly greater than K times the logarithmic order. -/
def Exceeds {G : Type} [Group G] [Finite G] (K : ℝ) (c : Colouring G) : Prop :=
  ∃ A : Finset G, K * L (Nat.card G) < A.card ∧ Bad c A
/-- For some fixed positive K the fraction of exceptional samples tends to zero. -/
def RealWhp (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ i ≥ j,
    (Nat.card {c : Colouring (G i) // Exceeds K c} : ℝ) /
      Nat.card (Colouring (G i)) < ε

/-- Theorem 3. The rank condition is necessary and sufficient along abelian families of growing order. -/
theorem abelian_iff (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : RealWhp G ↔ RankBound G := by
  sorry

open Filter Matrix
/-- An index set divided into blocks of sizes a and b. -/
abbrev Idx (a b : ℕ) := Fin a ⊕ Fin b
/-- The group of invertible square matrices over F with index type D. -/
abbrev Lin (F D : Type) [Field F] [Fintype D] [DecidableEq D] := (Matrix D D F)ˣ
/-- GL or SL in dimension at least two, modulo either the trivial subgroup or the full scalar subgroup, in characteristic p. -/
def Four (G : Type) [Group G] (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
    (f a b : ℕ), 1 ≤ f ∧ Nat.card F = p^f ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ a+1 ∧
    ∃ (B : Subgroup (Lin F (Idx a b))) (π : B →* G), Function.Surjective π ∧
      (B = ⊤ ∨ ∀ u : Lin F (Idx a b), u ∈ B ↔ u.val.det = 1) ∧
      (π.ker = ⊥ ∨ ∀ u : B, u ∈ π.ker ↔ ∃ c : F, u.val.val = c • (1 : Matrix _ _ F))
/-- The lower limit of log₂ p divided by log₂ L is strictly positive. -/
def PositiveLiminf (G : ℕ → Type) [∀ i, Finite (G i)] (p : ℕ → ℕ) : Prop :=
  0 < liminf (fun i => ((L (p i) / Real.logb 2 (L (Nat.card (G i))) : ℝ) : EReal)) atTop

/-- Theorem 4. In the four linear families the criterion is the positive lower limit of the logarithmic ratio. -/
theorem linear_iff (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p := by
  sorry

open Multiplicative Finset
/-- Least common multiple of the positive integers up to and including 2^(2^n). -/
def D (n : ℕ) := (Finset.range (2^(2^n)+1)).lcm (fun a => if a = 0 then 1 else a)

/-- The modulus is positive because all entries of the lcm are nonzero. -/
lemma Dpos (n : ℕ) : 0 < D n := by
  unfold D
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i _
  split <;> omega

/-- The tower modulus gives a nonzero natural number. -/
theorem d_ne (n : ℕ) : NeZero (D n) := ⟨(Dpos n).ne'⟩
attribute [instance] d_ne

/-- The direct product of n cyclic groups of order D n. -/
abbrev Tower (n : ℕ) := Fin n → Multiplicative (ZMod (D n))
section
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
end

/-- Corollary 1. The tower in Question 12.6 has a Cayley graph with both graph numbers bounded by one constant times log₂ of the order. -/
theorem question12_6_graph :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ c : Colouring (Tower n),
      ((cayley c).cliqueNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) ∧
      ((cayley c).indepNum : ℝ) ≤ C * Real.logb 2 (Nat.card (Tower n)) := by
  sorry

end PaperII.Families
