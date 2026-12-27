module

public import PaperII.Families.Uniform

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open PaperII.IID Finset
open scoped Classical

theorem all_bits_exact (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Colouring G) = 2^(bitSet G).card := by
  let D := (bitSet G).powerset
  let f : D → Colouring G := fun Z => decodeBits Z.val
  have hi : Function.Injective f := fun Z W h => Subtype.ext
    (decode_inj (mem_powerset.mp Z.property) (mem_powerset.mp W.property) h)
  rw [← card_powerset]
  exact le_antisymm all_bits ((Nat.card_eq_fintype_card.trans (Fintype.card_coe D)).ge.trans
    (Nat.card_le_card_of_injective f hi))

variable {G : Type} [Group G] [Finite G]

def maxBad (c : Colouring G) : ℕ :=
  let _ := Fintype.ofFinite G
  (univ.filter (fun A : Finset G => Bad c A)).sup Finset.card

theorem max_attained (c : Colouring G) :
    ∃ A : Finset G, maxBad c = A.card ∧ Bad c A := by
  let _ := Fintype.ofFinite G
  let D := univ.filter (fun A : Finset G => Bad c A)
  have he : D.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,false,by simp⟩⟩
  obtain ⟨A,hA,h⟩ := exists_mem_eq_sup D he Finset.card
  exact ⟨A,h,(mem_filter.mp hA).2⟩

theorem le_maxBad (c : Colouring G) (A : Finset G) (h : Bad c A) :
    A.card ≤ maxBad c := by
  let _ := Fintype.ofFinite G
  unfold maxBad
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem event_iff_max (c : Colouring G) (m : ℕ) : Event m c ↔ m ≤ maxBad c := by
  constructor
  · rintro ⟨A,hm,hA⟩
    exact hm.trans (le_maxBad c A hA)
  · intro h
    obtain ⟨A,he,hA⟩ := max_attained c
    exact ⟨A,h.trans_eq he,hA⟩

theorem exceeds_iff_max (c : Colouring G) (C : ℝ) :
    Exceeds C c ↔ C * L (Nat.card G) < (maxBad c : ℝ) := by
  constructor
  · rintro ⟨A,h,hA⟩
    exact h.trans_le (Nat.cast_le.mpr (le_maxBad c A hA))
  · intro h
    obtain ⟨A,he,hA⟩ := max_attained c
    rw [he] at h
    exact ⟨A,h,hA⟩

theorem small_exact (G : Type) [Group G] [Finite G] :
    IID.small G = Nat.card {H : Subgroup G // (Nat.card H : ℝ) ≤ L (Nat.card G)} := by
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ Nat.card G by exact_mod_cast (Nat.card_pos (α := G)))
  simp only [IID.small,L,← Nat.le_floor_iff hn,logFloor]

theorem tail_exact (G : Type) [Group G] [Finite G] (m : ℕ) :
    Tail G m ↔
      (Nat.card {c : Colouring G // m ≤ maxBad c} : ℝ) / Nat.card (Colouring G) ≤
        4*((m:ℝ)+3) * (2:ℝ)^(-((m/8 : ℕ):ℝ)) := by
  simp only [Tail,event_iff_max]
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,← div_eq_mul_inv,
    div_le_div_iff₀ (colour_card_pos G) (by positivity)]
  norm_cast

def RealIndependentBits : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ (G : Type)
    [Group G] [Finite G], 2 ≤ Nat.card G → N₀ ≤ Nat.card G →
    (IID.small G : ℝ) ≤ (Nat.card G:ℝ)^b → Tail G (C * Nat.log 2 (Nat.card G))

theorem independent_bits_iff_real : IndependentBits ↔ RealIndependentBits := by
  constructor
  · intro h b _
    obtain ⟨C₀,h₀,hc⟩ := h ⌈b⌉₊
    refine ⟨C₀,h₀,fun C hC => ?_⟩
    obtain ⟨N,hN⟩ := hc C hC
    refine ⟨N,fun G _ _ h2 hn he => hN G h2 hn ?_⟩
    have ht := he.trans (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ Nat.card G by exact_mod_cast (show 1 ≤ Nat.card G by omega)) (Nat.le_ceil b))
    rw [Real.rpow_natCast] at ht
    exact_mod_cast ht
  · intro h b
    obtain ⟨C₀,h₀,hc⟩ := h b (Nat.cast_nonneg _)
    refine ⟨C₀,h₀,fun C hC => ?_⟩
    obtain ⟨N,hN⟩ := hc C hC
    refine ⟨N,fun G _ _ h2 hn he => hN G h2 hn ?_⟩
    rw [Real.rpow_natCast]
    exact_mod_cast he

end PaperII.Families
