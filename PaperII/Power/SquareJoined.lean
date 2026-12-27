module

public import PaperII.Power.SquareCode
public import PaperII.Power.Joined

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace PaperII.Power
universe v

theorem two_primes_of_remaining (h : Tower.Remaining.{v}) : TwoPrimes.{v} :=
  two_primes_of_remaining_with h (descriptions squarePrice)

theorem simultaneous_prescriptions_of_remaining (h : Tower.Remaining.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_remaining_with h (descriptions squarePrice)

theorem literal_of_remaining (h : Tower.Remaining.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) :=
  literal_estimate (simultaneous_prescriptions_of_remaining h)

namespace SquareCase

def Allowed (G : Type v) [Group G] : Prop :=
  Group.IsSolvable G ∨ (Tower.support6 (Nat.card G)).card ≤ 3

theorem toLocal {G : Type v} [Group G] [Fintype G] (a : Allowed G) : Local G :=
  Or.imp_right (Tower.residueThree Nat.card_pos.ne') a

def SimultaneousPrescriptions : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], Allowed G → 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → ∀ M : Matching G,
      let n := ⌈C * scale G⌉₊
      ((failSet M n).card : ℝ) / Fintype.card (Bits M) ≤ error u n

def TwoPrimes : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type v) [Group G] [Fintype G], Allowed G → 2 ≤ Fintype.card G →
    ∃ c : G → Bool, Symm c ∧ (maximum c : ℝ) ≤ K * scale G

theorem simultaneous : SimultaneousPrescriptions.{v} := by
  obtain ⟨C₀,hC,u,hu,h⟩ := descriptions.{v} squarePrice
  refine ⟨C₀,hC,u,hu,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro G _ _ allow hG hs M
  have hp : 0 < C * scale G := mul_pos (by linarith) (by linarith [one_le_scale hG])
  obtain ⟨_,_,hv,hs',ht,B,⟨A⟩⟩ := hN G hG hs
  obtain ⟨D⟩ := assemble (cheap (toLocal allow) hG) hv hs' ht B A
  exact from_catalogue M (Nat.ceil_pos.mpr hp) hu (toCatalogue D)

theorem two_primes : TwoPrimes.{v} := by
  obtain ⟨C₀,hC,u,hu,h⟩ := simultaneous.{v}
  let C := C₀ + (u:ℝ) + 128
  have uc : 0 ≤ (u:ℝ) := by positivity
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨N,hN⟩ := h C (by unfold C; linarith)
  let K : ℝ := (N:ℝ) + 2*(C+1)
  have nk : (N:ℝ) ≤ K := by unfold K; linarith
  have ck : 2*(C+1) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) N]
  have kp : 0 < K := by linarith
  refine ⟨K,kp,?_⟩
  intro G _ _ allow hg
  have sc := one_le_scale hg
  by_cases hn : N ≤ Fintype.card G
  · let n := ⌈C * scale G⌉₊
    have cn : C ≤ (n : ℝ) := (le_mul_of_one_le_right cp.le sc).trans (Nat.le_ceil _)
    have un : u ≤ n := by exact_mod_cast (show (u:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    have ln : 128 ≤ n := by exact_mod_cast (show (128:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    obtain ⟨M⟩ := matching_exists G
    have strict : ((failSet M n).card : ℝ) / Fintype.card (Bits M) < 1 :=
      (hN G allow hg hn M).trans_lt (error_lt_one ln hu un)
    have good : ∃ w : Bits M, Successful n (colour M w) := by
      by_contra! he
      have e : failSet M n = univ := by ext w; simp [failSet,he w]
      rw [e,card_univ,div_self (by exact_mod_cast (Fintype.card_pos (α := Bits M)).ne')] at strict
      exact lt_irrefl _ strict
    obtain ⟨w,hw⟩ := good
    refine ⟨colour M w,symmetric M w,?_⟩
    have en : (n:ℝ) < C * scale G + 1 := Nat.ceil_lt_add_one (mul_nonneg cp.le (by linarith))
    have m : (maximum (colour M w) : ℝ) < 2*(n:ℝ) := by exact_mod_cast hw.1
    nlinarith only [m,en,sc,mul_le_mul_of_nonneg_right ck (by linarith : 0 ≤ scale G)]
  · refine ⟨fun _ => false,fun _ => rfl,?_⟩
    have t : maximum (fun _ : G => false) ≤ Fintype.card G :=
      maximumOn_le_iff.mpr (fun A _ _ => card_le_univ A)
    have tt : (maximum (fun _ : G => false) : ℝ) ≤ N :=
      by exact_mod_cast t.trans (le_of_not_ge hn)
    exact tt.trans (nk.trans (le_mul_of_one_le_right kp.le sc))

theorem literal_estimate :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], Allowed G → 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) := by
  obtain ⟨C₀,hC,u,hu,H⟩ := simultaneous.{v}
  refine ⟨C₀,hC,u,hu,fun C hc => ?_⟩
  obtain ⟨N,hN⟩ := H C hc
  refine ⟨N,?_⟩
  intro G _ _ a hg hsize M
  apply le_trans _ (hN G a hg hsize M)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,fun t => (mem_filter.mp hw).2 (literal M w t)⟩

end SquareCase
end PaperII.Power
