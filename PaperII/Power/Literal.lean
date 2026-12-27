module

public import PaperII.Power.Interface

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
universe v
variable {G : Type v} [Group G] [Fintype G]

/-- Inversion preserves the punctured subgroup used for a prescription. -/
theorem prescriptionInverseNe (H : Subgroup G) (x : Punctured H) :
    x.val⁻¹ ≠ 1 := inv_ne_one.mpr x.property

def LiteralSuccess (c : G → Bool) (n : ℕ) :=
  Symm c ∧ maximum c < 2*n ∧
  ∀ H : Subgroup G, (∃ a b : ℕ, Nat.card H = 2^a*3^b) →
    ∀ p : Punctured H → Bool, (∀ x : Punctured H, p ⟨x.val⁻¹,prescriptionInverseNe H x⟩ = p x) →
    Symm (patch H c (onSubgroup H p)) ∧
    maximum (patch H c (onSubgroup H p)) < max (3*n) (maximum (fill p)+n)

theorem literal (M : Matching G) (w : Bits M) {n : ℕ}
    (t : Successful n (colour M w)) : LiteralSuccess (colour M w) n := by
  refine ⟨symmetric M w,t.1,?_⟩
  intro H hs p hp
  refine ⟨?_,actual_prescription t H hs p hp⟩
  apply symm_patch H (symmetric M w)
  intro x hx
  by_cases e : x = 1
  · rw [e,inv_one]
  simp only [onSubgroup,dite_eq_left hx,dite_eq_left (H.inv_mem hx)]
  have he : (⟨x,hx⟩ : H) ≠ 1 := fun z => e (congrArg Subtype.val z)
  change fill p ((⟨x,hx⟩ : H)⁻¹) = fill p ⟨x,hx⟩
  simp only [fill,dite_eq_left he,dite_eq_left (inv_ne_one.mpr he)]
  exact hp ⟨_,he⟩

theorem literal_estimate (h : SimultaneousPrescriptions.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
       N₀ ≤ Fintype.card G → ∀ M : Matching G,
       let n := ⌈C * scale G⌉₊
       ((univ.filter fun w : Bits M => ¬ LiteralSuccess (colour M w) n).card : ℝ) /
          Fintype.card (Bits M) ≤
       u * (2 : ℝ)^(1-(n:ℝ)/8) + ∑ j ∈ Icc u n, (2:ℝ)^(1-((j*n:ℕ):ℝ)/8) := by
  obtain ⟨C₀,hC,u,hu,H⟩ := h
  refine ⟨C₀,hC,u,hu,fun C hc => ?_⟩
  obtain ⟨N,hN⟩ := H C hc
  refine ⟨N,?_⟩
  intro G _ _ hg hsize M
  apply le_trans _ (hN G hg hsize M)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,fun t => (mem_filter.mp hw).2 (literal M w t)⟩

end PaperII.Power
