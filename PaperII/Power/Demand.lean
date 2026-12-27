module

public import PaperII.Power.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power

/-- Counting the free coordinates, adapted from R03-B01 fixed_demand. -/
lemma free_coordinates {I : Type*} [Fintype I] [DecidableEq I] (B : Finset I) (S : Finset (I → Bool))
    (h : ∀ f ∈ S, ∀ g ∈ S, ∀ i ∈ B, f i = g i) :
    S.card * 2^B.card ≤ Fintype.card (I → Bool) := by
  let f : S → (↥(Bᶜ) → Bool) := fun g i => g.val i.val
  have hf : Function.Injective f := by
    intro g k e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ B
    · exact h _ g.property _ k.property i hi
    · exact congrFun e (⟨i,mem_compl.mpr hi⟩ : ↥(Bᶜ))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_compl] at hc
  rw [Fintype.card_fun,Fintype.card_bool]
  calc
    _ ≤ 2^(Fintype.card I - B.card) * 2^B.card := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (card_le_univ B)]

variable {G : Type*} [Group G] [Fintype G] (M : Matching G)

lemma key_inj {w : Bits M} {a b : Finset G}
    (hc : paint M w a = paint M w b) (e : key M a = key M b) : a = b := by
  by_cases ha : a ∈ M.S
  · by_cases hb : b ∈ M.S
    · exact sq_inj (M.valid a ha).1 (M.valid b hb).1 (by simpa [key,ha,hb] using e)
    · simp only [paint, ite_eq_left ha, ite_eq_right hb, e] at hc
      simp at hc
  · by_cases hb : b ∈ M.S
    · simp only [paint, ite_eq_right ha, ite_eq_left hb, e] at hc
      simp at hc
    · simpa [key,ha,hb] using e

def demand (D : Finset G) (i : Bool) : Finset (Bits M) :=
  univ.filter (fun w => ∀ g ∈ D, colour M w g = i)

def monoEvent (D : Finset G) : Finset (Bits M) :=
  univ.filter (fun w => Mono (colour M w) D)

lemma fixed_demand (D : Finset G) (hn : 1 ∉ D) (i : Bool) :
    ((demand M D i).card : ℝ) * 2 ^ ((D.card : ℝ) / 2) ≤ Fintype.card (Bits M) := by
  by_cases hd : (demand M D i).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hd]
    simp
  obtain ⟨w,hw⟩ := hd
  let V := D.image orb
  have hit (v) (hv : v ∈ V) : key M v ∈ coords M := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨g,mem_erase.mpr ⟨fun e => hn (e ▸ hg),mem_univ _⟩,rfl⟩
  let ind : ↥V → ↥(coords M) := fun v => ⟨_,hit _ v.property⟩
  have force (f : Bits M) (hf : f ∈ demand M D i) (v : V) :
      paint M f v.val = i := by
    obtain ⟨v,hv⟩ := v
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hf).2 _ hg
  have inj : Function.Injective ind := by
    intro a b e
    exact Subtype.ext (key_inj M ((force w hw a).trans (force w hw b).symm)
      (congrArg Subtype.val e))
  let B := univ.image ind
  have hc : B.card = V.card := by
    unfold B
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have he := free_coordinates B (demand M D i) (by
    intro f hf g hg j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    have e := (force f hf v).trans (force g hg v).symm
    by_cases hv : v.val ∈ M.S <;>
      simpa [paint,hv,bit,hit _ v.property,ind] using e)
  rw [hc] at he
  have cover : D ⊆ V.biUnion id := by
    intro g hg
    exact mem_biUnion.mpr ⟨orb g,mem_image_of_mem _ hg,by simp [orb]⟩
  have bound : D.card ≤ V.card * 2 := by
    apply (card_le_card cover).trans
    apply card_biUnion_le_card_mul
    intro v hv
    obtain ⟨g,_,rfl⟩ := mem_image.mp hv
    exact (card_insert_le _ _).trans (by simp)
  have br : (D.card : ℝ) ≤ (V.card : ℝ)*2 := by exact_mod_cast bound
  calc
    _ ≤ ((demand M D i).card : ℝ) * 2 ^ (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith)) (by positivity)
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast he

theorem mono_bound (D : Finset G) (hn : 1 ∉ D) :
    ((monoEvent M D).card : ℝ) ≤ Fintype.card (Bits M) *
      (2 : ℝ) ^ (1 - (D.card : ℝ)/2) := by
  have sub : monoEvent M D ⊆ demand M D false ∪ demand M D true := by
    intro w hw
    obtain ⟨i,hi⟩ := (mem_filter.mp hw).2
    cases i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  have hh : ((monoEvent M D).card : ℝ) ≤
      ((demand M D false).card : ℝ) + (demand M D true).card := by exact_mod_cast he
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  rw [add_mul]
  linarith only [fixed_demand M D hn false, fixed_demand M D hn true]

/-- A purely deterministic demand family. Neither the matching nor the
sample appears in the type, or in its covering property. -/
structure Catalogue (G : Type*) [Group G] (n u : ℕ) where
  lists : ℕ → Finset (Finset G)
  size : ∀ j ∈ Icc 1 n, ((lists j).card : ℝ) ≤
    (2 : ℝ) ^ ((((if j < u then 1 else j : ℕ) * n : ℕ) : ℝ) / 8)
  legal : ∀ j ∈ Icc 1 n, ∀ D ∈ lists j,
    1 ∉ D ∧ (if j < u then 1 else j) * n ≤ 2*D.card
  covers : ∀ X Y : Finset G, X.card = n → Y.card = n → Disjoint X Y →
    Admissible X → ∃ j ∈ Icc 1 n, ∃ D ∈ lists j, D ⊆ cross X Y

def failSet (n : ℕ) := univ.filter (fun w : Bits M => ¬ Successful n (colour M w))
def rate (k : ℕ) := (2 : ℝ) ^ (1 - (k : ℝ) / 8)
def error (u n : ℕ) := (u : ℝ)*rate n + ∑ j ∈ Icc u n, rate (j*n)

lemma family_bound (F : Finset (Finset G)) (k : ℕ)
    (sz : (F.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ)/8))
    (h : ∀ D ∈ F, 1 ∉ D ∧ k ≤ 2*D.card) :
    ((F.biUnion (monoEvent M)).card : ℝ) ≤ (Fintype.card (Bits M) : ℝ) * rate k := by
  let q := 1 - (k : ℝ) / 4
  let N : ℝ := Fintype.card (Bits M)
  have bound (D) (hd : D ∈ F) :
      ((monoEvent M D).card : ℝ) ≤ N * (2 : ℝ) ^ q := by
    apply (mono_bound M D (h D hd).1).trans
    have h' : (k : ℝ) ≤ 2 * (D.card : ℝ) := by exact_mod_cast (h D hd).2
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold q; linarith))
      (by positivity)
  calc
    _ ≤ ∑ D ∈ F, ((monoEvent M D).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := F) (t := monoEvent M))
    _ ≤ ∑ _D ∈ F, N * (2 : ℝ) ^ q := sum_le_sum bound
    _ = (F.card : ℝ) * (N * 2 ^ q) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ((k : ℝ)/8) * (N * 2 ^ q) :=
      mul_le_mul_of_nonneg_right sz (by unfold N; positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have hq : (k : ℝ)/8 + q = 1 - (k : ℝ)/8 := by unfold q; ring
      rw [hq]; rfl

set_option maxHeartbeats 700000 in
theorem from_catalogue {n u : ℕ} (hn : 0 < n) (_hu : 0 < u) (C : Catalogue G n u) :
    ((failSet M n).card : ℝ) / Fintype.card (Bits M) ≤ error u n := by
  let T (j : ℕ) := if j ∈ Icc 1 n then (C.lists j).biUnion (monoEvent M) else ∅
  let R := (range u) ∪ (Icc u n)
  have cover : failSet M n ⊆ R.biUnion T := by
    intro w hw
    have ng : ¬ Good n (colour M w) := fun h => (mem_filter.mp hw).2 (uniform_event M w hn h)
    unfold Good at ng
    push Not at ng
    unfold Mono at ng
    obtain ⟨X,Y,hx,hy,hd,ha,i,hi⟩ := ng
    obtain ⟨j,hj,D,hD,hs⟩ := C.covers X Y hx hy hd ha
    have jr : j ∈ R := by
      rcases lt_or_ge j u with h|h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_Icc.mpr ⟨h,(mem_Icc.mp hj).2⟩)
    refine mem_biUnion.mpr ⟨j,jr,?_⟩
    simp only [T,ite_eq_left hj]
    exact mem_biUnion.mpr ⟨D,hD,mem_filter.mpr ⟨mem_univ _,i,fun g h => hi g (hs h)⟩⟩
  let N : ℝ := Fintype.card (Bits M)
  have cost (j : ℕ) : ((T j).card : ℝ) ≤ N * rate ((if j < u then 1 else j)*n) := by
    unfold T
    split
    next h => exact family_bound M _ _ (C.size _ h) (C.legal _ h)
    next => simp only [card_empty,Nat.cast_zero]; unfold N rate; positivity
  have dis : Disjoint (range u) (Icc u n) :=
    disjoint_left.mpr fun _ a b => (mem_range.mp a).not_ge (mem_Icc.mp b).1
  have hn' : 0 < (Fintype.card (Bits M) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn',mul_comm]
  calc
    _ ≤ ∑ j ∈ R, ((T j).card : ℝ) := by
      exact_mod_cast ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ j ∈ R, N * rate ((if j < u then 1 else j)*n) := sum_le_sum (fun j _ => cost j)
    _ = _ := by
      unfold R
      rw [← Finset.mul_sum,sum_union dis]
      have s : (∑ j ∈ range u, rate ((if j < u then 1 else j)*n)) = (u : ℝ)*rate n := by
        calc
          _ = ∑ _j ∈ range u, rate n := sum_congr rfl fun j hj => by
            rw [ite_eq_left (mem_range.mp hj),one_mul]
          _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
      rw [s]
      unfold error
      have t : (∑ j ∈ Icc u n, rate ((if j < u then 1 else j)*n)) =
          ∑ j ∈ Icc u n, rate (j*n) :=
        sum_congr rfl fun j hj => by rw [ite_eq_right (not_lt.mpr (mem_Icc.mp hj).1)]
      rw [t]
end PaperII.Power
