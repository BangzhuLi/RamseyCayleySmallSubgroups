module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperII.IID

@[expose] public section

/-! Recover the manuscript's real parameters and its maximum on actual subsets. -/
namespace PaperII.IID
noncomputable section
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Group G] [Finite G]

def goodSets (c : Colouring G) : Finset (Finset G) :=
  let _ := Fintype.ofFinite G
  Finset.univ.filter (Bad c)

def maximum (c : Colouring G) : ℕ := (goodSets c).sup Finset.card

theorem mem_good {A : Finset G} {c : Colouring G} : A ∈ goodSets c ↔ Bad c A := by
  simp [goodSets]

theorem event_iff (m : ℕ) (c : Colouring G) : Event m c ↔ m ≤ maximum c := by
  constructor
  · rintro ⟨A,hm,ha⟩
    exact hm.trans (Finset.le_sup (f := Finset.card) (mem_good.mpr ha))
  · have he : (goodSets c).Nonempty :=
      ⟨∅, mem_good.mpr ⟨false,fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩⟩
    obtain ⟨A,hA,h⟩ := Finset.exists_mem_eq_sup _ he Finset.card
    exact fun hm => ⟨A,hm.trans_eq h,mem_good.mp hA⟩

def prob (G : Type) [Group G] [Finite G] (m : ℕ) : ℝ :=
  (Nat.card {c : Colouring G // m ≤ maximum c} : ℝ) / Nat.card (Colouring G)

theorem tail_iff (m : ℕ) : Tail G m ↔
    prob G m ≤ 4 * ((m:ℝ)+3) * (2:ℝ)^(-((m/8:ℕ):ℝ)) := by
  have : Nonempty (Colouring G) := ⟨⟨fun _ => false, fun _ => rfl⟩⟩
  have hp : 0 < (Nat.card (Colouring G):ℝ) := by exact_mod_cast Nat.card_pos
  unfold Tail prob
  simp only [event_iff]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ hp (by positivity)]
  norm_cast

def smallReal (G : Type) [Group G] [Finite G] : ℕ :=
  Nat.card {H : Subgroup G // (Nat.card H : ℝ) ≤ Real.logb 2 (Nat.card G)}

theorem floor_log (n : ℕ) : ⌊Real.logb 2 n⌋₊ = Nat.log 2 n := by
  simpa using Real.natFloor_logb_natCast 2 n

theorem small_eq_real (G : Type) [Group G] [Finite G] : small G = smallReal G := by
  have h : 0 ≤ Real.logb 2 (Nat.card G) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α:=G)))
  unfold small smallReal
  rw [← floor_log]
  simp only [Nat.le_floor_iff h]

def RealStatement : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ N₀ : ℕ, ∀ (G : Type)
    [Group G] [Finite G], 2 ≤ Nat.card G → N₀ ≤ Nat.card G →
    (smallReal G : ℝ) ≤ (Nat.card G : ℝ)^b →
    let m := C * ⌊Real.logb 2 (Nat.card G)⌋₊
    prob G m ≤ 4 * ((m:ℝ)+3) * (2:ℝ)^(-((m/8:ℕ):ℝ))

theorem statement_iff : IndependentBits ↔ RealStatement := by
  constructor
  · intro H b _
    obtain ⟨K,hK,h⟩ := H ⌈b⌉₊
    refine ⟨K,hK,fun C hC => ?_⟩
    obtain ⟨N,hN⟩ := h C hC
    refine ⟨N,?_⟩
    intro G _ _ h2 hn hs
    simp only [floor_log, ← tail_iff]
    apply hN G h2 hn
    have hh := hs.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Nat.card_pos (α:=G))) (Nat.le_ceil b))
    rw [Real.rpow_natCast, ← small_eq_real] at hh
    exact_mod_cast hh
  · intro H b
    obtain ⟨K,hK,h⟩ := H b (by positivity)
    refine ⟨K,hK,fun C hC => ?_⟩
    obtain ⟨N,hN⟩ := h C hC
    refine ⟨N,?_⟩
    intro G _ _ h2 hn hs
    have hh := hN G h2 hn
    simp only [floor_log, ← tail_iff, Real.rpow_natCast, ← small_eq_real] at hh
    exact hh (by exact_mod_cast hs)

theorem independent_bits_real : RealStatement := statement_iff.mp independent_bits

end
end PaperII.IID
