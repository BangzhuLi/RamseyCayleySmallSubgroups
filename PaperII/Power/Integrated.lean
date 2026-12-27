module

public import PaperII.Power.BudgetProof
public import PaperII.Power.TowerProof
public import PaperII.Power.SeedTable

@[expose] public section

/-! Consume the two actual R02 snapshots. In particular we need small tables
at ONE fixed cutoff only. The two generators are still an explicit input. -/
noncomputable section
namespace PaperII.Power
open Finset Coding
universe v

def fixedK : ℕ := 32*(1537+2*deg 2)

theorem fixedK_value : fixedK = 50272 := by decide

def SmallTables : Prop :=
  ∃ A a d n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∃ T : ℕ → Subgroup G → Finset (Finset G), ∀ j ∈ Icc 1 n, j ≤ boundary fixedK n →
    (∀ I, (T j I).card ≤ smallLimit (Fintype.card G) n A a d j) ∧
    ∀ X Y : Finset G, Layer X Y n j →
      ∃ I : Subgroup G, Nat.card I ≤ 256*n*j^30 ∧
        (cross (elems I) X).card ≤ densityLoss j * X.card ∧
        ∃ Z ∈ T j I, Z.card ≤ n^A ∧ Seed X Y Z n

theorem descriptions_of_small (b : ℕ) (h : SmallTables.{v}) : Descriptions.{v} b := by
  obtain ⟨A,a,d,n₀,hg⟩ := h
  obtain ⟨u,hu,hm⟩ := choose_u (deg A)
  obtain ⟨R,hR,hr⟩ := choose_c A 1537 b u
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨R,h1,u,hu,fun C hC => ?_⟩
  have e : R ≤ ⌈C⌉₊ := by exact_mod_cast hC.trans (Nat.le_ceil C)
  obtain ⟨M,hM⟩ := ready_eventually (le_refl fixedK) hu hm (hr _ e) a d
  refine ⟨2^(6*(M+n₀+128)),?_⟩
  intro G _ _ hG hN
  let n := ⌈C * scale G⌉₊
  have s := scaled hG (h1.trans hC)
  have en : M+n₀+128 ≤ n := enough s hN
  have r := hM n (by omega)
  obtain ⟨T,t⟩ := hg n (by omega) G hG
  obtain ⟨x,y,q⟩ := short_ok r.big
  let z := seedSize n fixedK A
  let l := seedCount (Fintype.card G) n fixedK 1537 A a d
  have bounds : SeedBounds (Fintype.card G) n fixedK 1537 A a d z l := canonical_bounds ..
  have hn : 128 ≤ n := by omega
  have geom : Nonempty (Geometry G n (boundary fixedK n) z l) := by
    refine ⟨⟨T,Geo.largeTable G n,?_,?_,?_,?_⟩⟩
    · intro j hj hcut
      simpa only [l,seedCount,ite_eq_left hcut] using (t j hj hcut).1
    · intro j _ hcut
      simpa only [l,seedCount,ite_eq_right (not_le.mpr hcut)] using Geo.large_card G hn j
    · intro j hj hcut
      simpa only [z,seedSize,ite_eq_left hcut] using (t j hj hcut).2
    · intro j hj hcut X Y layer
      simpa only [z,seedSize,ite_eq_right (not_le.mpr hcut)] using Geo.large_hits hn hj layer
  exact ⟨short n,boundary fixedK n,x,y,q,make r s bounds,geom⟩

theorem simultaneous_of_pair_small (pair : Tower.PairGeneration.{v}) (h : SmallTables.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_pair pair (descriptions_of_small unitCost h)

theorem two_primes_of_pair_small (pair : Tower.PairGeneration.{v}) (h : SmallTables.{v}) :
    TwoPrimes.{v} :=
  two_primes_of_pair pair (descriptions_of_small unitCost h)

theorem simultaneous_of_pair_geo (pair : Tower.PairGeneration.{v}) (h : GeometricInput.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_pair pair (unit_descriptions h)

theorem two_primes_of_pair_geo (pair : Tower.PairGeneration.{v}) (h : GeometricInput.{v}) :
    TwoPrimes.{v} :=
  two_primes_of_pair pair (unit_descriptions h)

end PaperII.Power
