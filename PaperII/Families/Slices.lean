module

public import PaperII.Families.Lower
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section

/- Migrated from the project's AlonGeneral-R01-B03-Checks.lean,
   sections on sizes, bit counting and boxes. -/
set_option autoImplicit false
noncomputable section
namespace PaperII.Families


/-- The power ratio is nondecreasing from exponent one, including p = 2. -/
theorem exponent_ratio {p a n : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (han : a ≤ n) :
    n * p ^ a ≤ a * p ^ n := by
  induction n, han using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h : n+1 ≤ n*p := by nlinarith
    calc
      (n+1) * p^a ≤ n*p*p^a := Nat.mul_le_mul_right _ h
      _ = n*p^a*p := by ring
      _ ≤ a*p^n*p := Nat.mul_le_mul_right _ ih
      _ = a*p^(n+1) := by ring

/-- Integer slice size bounds, with k = n + 1. -/
theorem box_size {p M n : ℕ} (hp : 2 ≤ p) (lo : p^n < M) (hi : M ≤ p^(n+1)) :
    let t := M / p^n
    1 ≤ t ∧ t ≤ p ∧ M ≤ 2*(p^n*t) ∧ p^n*t ≤ M ∧ p^n*min p (2*t-1) ≤ 2*M := by
  dsimp
  have pos : 0 < p^n := by positivity
  have h1 := Nat.mul_div_le M (p^n)
  have h2 := Nat.lt_div_mul_add (a:=M) pos
  rw [Nat.mul_comm (M / p^n)] at h2
  have h3 : 1 ≤ M / p^n := Nat.div_pos lo.le pos
  have h4 := Nat.mul_le_mul_left (p^n) h3
  rw [mul_one] at h4
  rw [pow_succ] at hi
  refine ⟨h3, Nat.le_of_mul_le_mul_left (le_trans h1 hi) pos, by omega, h1, ?_⟩
  calc
    _ ≤ p^n*(2*(M / p^n)) := Nat.mul_le_mul_left _ ((min_le_right _ _).trans (Nat.sub_le _ _))
    _ = 2*(p^n*(M/p^n)) := by ring
    _ ≤ 2*M := Nat.mul_le_mul_left _ h1

/-- A uniform overlap bound. No asymptotics or assumptions on p versus rank. -/
theorem shared_cap {p M k a : ℕ} (hp : 2 ≤ p) (hk : k = Nat.clog p M)
    (ha : 1 ≤ a) (hak : a ≤ k) :
    k * min (p^a) (2*M) ≤ 2*a*M := by
  rcases hak.eq_or_lt with h | h
  · rw [← h]
    calc
      _ ≤ a * (2*M) := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = _ := by ring
  have hlo : p^(k-1) < M := Nat.pow_lt_of_lt_clog (by omega)
  have hrat := exponent_ratio hp ha (show a ≤ k-1 by omega)
  calc
    _ ≤ (2*(k-1)) * p^a := Nat.mul_le_mul (by omega) (min_le_left _ _)
    _ = 2*((k-1)*p^a) := by ring
    _ ≤ 2*(a*M) := Nat.mul_le_mul_left _ (hrat.trans (Nat.mul_le_mul_left _ hlo.le))
    _ = _ := by ring

section Bits
variable {α : Type*} [DecidableEq α]

/-- A bit assignment is encoded by the subset of bits set to zero. -/
def good (U S : Finset α) := U.powerset.filter (fun Z => Disjoint Z S)

theorem good_card (U S : Finset α) : (good U S).card = 2^(U \ S).card := by
  have e : good U S = (U \ S).powerset := by
    ext Z
    simp only [good, Finset.mem_filter, Finset.mem_powerset, Finset.disjoint_left,
      Finset.subset_iff, Finset.mem_sdiff]
    grind
  rw [e, Finset.card_powerset]

/-- Exact pair correlation, with the probability denominators cleared. -/
theorem joint_bits (U S T : Finset α) (hs : S ⊆ U) (ht : T ⊆ U) :
    (good U S ∩ good U T).card * U.powerset.card =
      (good U S).card * (good U T).card * 2^(S ∩ T).card := by
  have e : good U S ∩ good U T = good U (S ∪ T) := by
    ext Z
    simp only [good, Finset.mem_filter, Finset.mem_inter, Finset.disjoint_left, Finset.mem_union]
    grind
  rw [e, good_card, Finset.card_powerset, good_card, good_card, ← pow_add, ← pow_add, ← pow_add]
  have hu : S ∪ T ⊆ U := Finset.union_subset hs ht
  have h1 := Finset.card_sdiff_add_card_eq_card hs
  have h2 := Finset.card_sdiff_add_card_eq_card ht
  have h3 := Finset.card_sdiff_add_card_eq_card hu
  have h4 := Finset.card_union_add_card_inter S T
  congr 1
  omega
end Bits

section Boxes
open Finset
variable {p : ℕ}

def interval (p t : ℕ) : Finset (ZMod p) := (range t).image (fun a : ℕ => (a : ZMod p))

theorem interval_card {t : ℕ} (ht : t ≤ p) : (interval p t).card = t := by
  unfold interval
  rw [card_image_of_injOn, card_range]
  intro a ha b hb e
  have ha' := (mem_range.mp ha).trans_le ht
  have hb' := (mem_range.mp hb).trans_le ht
  have eq := congrArg ZMod.val e
  simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using eq

theorem interval_diff {t : ℕ} {x y : ZMod p} (hx : x ∈ interval p t)
    (hy : y ∈ interval p t) :
    x - y ∈ interval p t ∪ (interval p t).image Neg.neg := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [mem_range] at ha hb
  rcases le_total b a with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨a-b,mem_range.mpr (by omega),Nat.cast_sub h⟩)
  · refine mem_union_right _ (mem_image.mpr ⟨((b-a : ℕ) : ZMod p),
      mem_image.mpr ⟨b-a,mem_range.mpr (by omega),rfl⟩,?_⟩)
    rw [Nat.cast_sub h, neg_sub]

variable (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V]
def box (p t : ℕ) : Finset (V × ZMod p) := univ ×ˢ interval p t
def differences {A : Type*} [Sub A] [DecidableEq A] (s : Finset A) :=
  (s ×ˢ s).image (fun z => z.1 - z.2)

theorem box_differences {t : ℕ} (ht : t ≤ p) :
    (box V p t).card = Fintype.card V * t ∧
    (differences (box V p t)).card ≤ 2 * (box V p t).card := by
  let J := interval p t
  have hb : (box V p t).card = Fintype.card V * t := by
    rw [box, card_product, card_univ, interval_card ht]
  refine ⟨hb,?_⟩
  have sub : differences (box V p t) ⊆
      (univ : Finset V) ×ˢ (J ∪ J.image Neg.neg) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact mem_product.mpr ⟨mem_univ _, interval_diff (mem_product.mp hx).2 (mem_product.mp hy).2⟩
  have hJ : J.card = t := interval_card ht
  have hu : (J ∪ J.image Neg.neg).card ≤ t+t :=
    (card_union_le _ _).trans (Nat.add_le_add hJ.le (card_image_le.trans hJ.le))
  refine (card_le_card sub).trans ?_
  rw [card_product, card_univ, hb]
  exact (Nat.mul_le_mul_left _ hu).trans (by apply le_of_eq; ring)
end Boxes

end PaperII.Families
