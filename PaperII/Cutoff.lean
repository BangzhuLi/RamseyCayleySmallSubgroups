module

public import PaperII.Interface
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! All subgroups are actual subgroups of the given group.
At each doubling of a cutoff only one group element needs to be added. -/
namespace PaperII.IID
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {G : Type} [Group G] [Fintype G]

private theorem double_le {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have eq := H.relIndex_mul_card K
  rw [inf_of_le_left h.le] at eq
  have hp : 0 < H.relIndex K := by
    by_contra! h0
    have hzero : H.relIndex K = 0 := by omega
    rw [hzero, zero_mul] at eq
    exact (Nat.card_pos (α := K)).ne' eq.symm
  have hne : H.relIndex K ≠ 1 := fun e =>
    h.not_ge (Subgroup.relIndex_eq_one.mp e)
  exact (Nat.mul_le_mul_right _ (show 2 ≤ H.relIndex K by omega)).trans_eq eq

def extend (K : Subgroup G) (x : G) : Subgroup G :=
  Subgroup.closure (insert x (K : Set G))

private theorem previous (H : Subgroup G) (t : ℕ) (ht : 1 ≤ t)
    (h : Nat.card H ≤ 2 * t) :
    ∃ K : Subgroup G, Nat.card K ≤ t ∧ ∃ x : G, extend K x = H := by
  classical
  by_cases hs : Nat.card H ≤ t
  · refine ⟨H,hs,1,?_⟩
    unfold extend
    rw [Set.insert_eq_of_mem H.one_mem, Subgroup.closure_eq]
  let : Finite (Subgroup G) := Finite.of_injective
    (fun J : Subgroup G => (J : Set G)) (fun _ _ e => SetLike.coe_injective e)
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let P := univ.filter (fun K : Subgroup G => K < H)
  have hbot : (⊥ : Subgroup G) < H := by
    apply lt_of_le_of_ne bot_le
    intro e
    exact hs ((Subgroup.card_eq_one.mpr e.symm).le.trans ht)
  obtain ⟨K,hK,hmax⟩ := exists_max_image P (fun K => Nat.card K)
    ⟨⊥,mem_filter.mpr ⟨mem_univ _,hbot⟩⟩
  have hk : K < H := (mem_filter.mp hK).2
  have hsize := (double_le hk).trans h
  have hx : ∃ x ∈ H, x ∉ K := by
    by_contra! hno
    exact hk.not_ge (fun x hx => hno x hx)
  obtain ⟨x,hx,hout⟩ := hx
  refine ⟨K,by omega,x,?_⟩
  have hu : extend K x ≤ H := (Subgroup.closure_le H).mpr
    (Set.insert_subset hx hk.le)
  have hl : K < extend K x := by
    apply lt_of_le_not_ge
    · exact fun y hy => Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)
    · exact fun e => hout (e (Subgroup.subset_closure (Set.mem_insert _ _)))
  by_contra he
  have hm := hmax (extend K x) (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne hu he⟩)
  have h2 := double_le hl
  have hpos := Nat.card_pos (α := K)
  change Nat.card (extend K x) ≤ Nat.card K at hm
  omega

theorem kernel_list (t d : ℕ) (ht : 1 ≤ t) :
    ∃ P : Finset (Subgroup G),
      P.card ≤ Nat.card {H : Subgroup G // Nat.card H ≤ t} * (Fintype.card G)^d ∧
      ∀ H : Subgroup G, Nat.card H ≤ 2^d * t → H ∈ P := by
  classical
  let : Finite (Subgroup G) := Finite.of_injective
    (fun J : Subgroup G => (J : Set G)) (fun _ _ e => SetLike.coe_injective e)
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  induction d with
  | zero =>
    refine ⟨univ.filter (fun H : Subgroup G => Nat.card H ≤ t), ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pow_zero, mul_one]
    · intro H h
      exact mem_filter.mpr ⟨mem_univ _,by simpa using h⟩
  | succ d ih =>
    obtain ⟨P,hP,hcover⟩ := ih
    refine ⟨(P ×ˢ (univ : Finset G)).image (fun z => extend z.1 z.2), ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product,card_univ,pow_succ,← mul_assoc]
      exact Nat.mul_le_mul_right _ hP
    · intro H h
      rw [pow_succ',mul_assoc] at h
      obtain ⟨K,hK,x,hx⟩ := previous H _ (Nat.mul_pos (Nat.two_pow_pos _) ht) h
      exact mem_image.mpr ⟨(K,x),mem_product.mpr ⟨hcover K hK,mem_univ _⟩,hx⟩

end
end PaperII.IID
