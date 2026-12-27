module

public import PaperII.Interface
public import PaperII.Families.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace PaperII.Families
open PaperII.IID
set_option autoImplicit false

theorem logFloor (n : ℕ) : ⌊Real.logb 2 n⌋₊ = Nat.log 2 n := by
  simpa using Real.natFloor_logb_natCast 2 n

theorem square_step (t : ℕ) : (t+1)^2 ≤ 4 * 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases h : t < 2
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> decide
    rw [pow_succ 2 t]
    nlinarith [show 2 ≤ t by omega, Nat.mul_le_mul (show 2 ≤ t by omega) (show 2 ≤ t by omega)]

theorem error_budget (m k : ℕ) (h : 2048 * (k+1) ≤ m) :
    4 * (m+3) * k < 2^(m/8) := by
  let t := m / 8
  have h1 : 256 * (k+1) ≤ t := by dsimp [t]; omega
  have h2 : m + 3 ≤ 10 * (t+1) := by dsimp [t]; omega
  have h3 : 160 * k < t + 1 := by omega
  have h4 := Nat.mul_lt_mul_of_pos_right h3 (Nat.succ_pos t)
  have h5 := Nat.mul_le_mul_right k h2
  change _ < 2^t
  nlinarith [square_step t]

theorem tail_to_rate (G : Type) [Group G] [Finite G] (m k : ℕ)
    (h : 2048 * (k+1) ≤ m) (ht : Tail G m) :
    Nat.card {c : Colouring G // Event m c} * k < Nat.card (Colouring G) := by
  classical
  let _ : Nonempty (Colouring G) := ⟨⟨fun _ => false, fun _ => rfl⟩⟩
  let a := Nat.card {c : Colouring G // Event m c}
  let b := Nat.card (Colouring G)
  change a * 2^(m/8) ≤ 4 * (m+3) * b at ht
  by_contra hbad
  have hg : b ≤ a * k := le_of_not_gt hbad
  apply (Nat.mul_le_mul_right (2^(m/8)) hg).not_gt
  calc
    a * k * 2^(m/8) = a * 2^(m/8) * k := by ring
    _ ≤ 4 * (m+3) * b * k := Nat.mul_le_mul_right k ht
    _ = b * (4 * (m+3) * k) := by ring
    _ < b * 2^(m/8) := Nat.mul_lt_mul_of_pos_left (error_budget m k h)
      (Nat.card_pos (α := Colouring G))

theorem existence_of_rate (G : Type) [Group G] [Finite G] (m : ℕ)
    (h : Nat.card {c : Colouring G // Event m c} < Nat.card (Colouring G)) :
    ∃ c : Colouring G, ∀ A : Finset G, Bad c A → A.card < m := by
  classical
  by_contra! hneg
  have he (c : Colouring G) : Event m c := by
    obtain ⟨A,hA,hs⟩ := hneg c
    exact ⟨A,hs,hA⟩
  exact h.not_ge (Nat.card_le_card_of_injective
    (fun c : Colouring G => (⟨c,he c⟩ : {c : Colouring G // Event m c}))
    (fun _ _ e => congrArg Subtype.val e))

theorem small_of_rank (G : Type) [CommGroup G] [Finite G] (b : ℕ)
    (hs : (Nat.log 2 (Nat.log 2 (Nat.card G)) + 1) * (Group.rank G + 1)
      ≤ Nat.log 2 (Nat.card G) * b) :
    IID.small G ≤ Nat.card G ^ b := by
  let l := Nat.log 2 (Nat.card G)
  calc
    IID.small G ≤ l ^ (Group.rank G+1) := abelian_small G l
    _ ≤ (2^(Nat.log 2 l+1))^(Group.rank G+1) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le _
    _ ≤ (2^l)^b := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) hs
    _ ≤ Nat.card G ^ b := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.card_pos (α := G)).ne') _

def Whp (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ k : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀,
    Nat.card {c : Colouring (G i) // Event (C * Nat.log 2 (Nat.card (G i))) c} * k <
      Nat.card (Colouring (G i))

theorem whp_of_count (iid : IndependentBits)
    (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (grow : ∀ R : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, R ≤ Nat.card (G i))
    (count : ∃ b i₀ : ℕ, ∀ i ≥ i₀, IID.small (G i) ≤ Nat.card (G i)^b) :
    Whp G := by
  obtain ⟨b,j,hj⟩ := count
  obtain ⟨C,hC,ht⟩ := iid b
  obtain ⟨N,hN⟩ := ht C le_rfl
  refine ⟨C,hC,fun k => ?_⟩
  obtain ⟨i₀,hi⟩ := grow (max (max 2 N) (2^(2048*(k+1))))
  refine ⟨max j i₀,fun i h => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp (hi i (le_trans (le_max_right _ _) h))
  obtain ⟨h3,h4⟩ := max_le_iff.mp h1
  apply tail_to_rate _ _ _ _ (hN _ h3 h4 (hj _ (le_trans (le_max_left _ _) h)))
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) h2).trans (Nat.le_mul_of_pos_left _ hC)

theorem abelian_sufficient_of_independent_bits (iid : IndependentBits)
    (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : ∀ R : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, R ≤ Nat.card (G i))
    (rank : ∃ b j : ℕ, ∀ i ≥ j, (Nat.log 2 (Nat.log 2 (Nat.card (G i))) + 1) *
      (Group.rank (G i) + 1) ≤ Nat.log 2 (Nat.card (G i)) * b) : Whp G := by
  obtain ⟨b,j,hj⟩ := rank
  exact whp_of_count iid G grow ⟨b,j,fun i h => small_of_rank _ b (hj i h)⟩

end PaperII.Families
