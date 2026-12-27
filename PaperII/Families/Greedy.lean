module

public import PaperII.Families.Direct

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset PaperII.IID
variable {G : Type} [Group G] [DecidableEq G]

theorem delta_mono {A B : Finset G} (h : A ⊆ B) : delta A ⊆ delta B := by
  apply image_mono
  exact product_subset_product h h

theorem delta_step {A U : Finset G} (hu : 0 < U.card)
    (h : 2*(delta U).card < A.card) :
    ∃ x ∈ A, x ∉ U ∧ 2*(delta U).card + U.card ≤ 2*(delta (insert x U)).card := by
  let T (x : G) := U.filter (fun u => u⁻¹*x ∉ delta U)
  have h1 (u : G) : A.card ≤ 2 * (A.filter (fun x => u⁻¹*x ∉ delta U)).card := by
    have b : (A.filter (fun x => u⁻¹*x ∈ delta U)).card ≤ (delta U).card :=
      card_le_card_of_injOn (fun x => u⁻¹*x) (fun _ hx => (mem_filter.mp hx).2)
        (fun _ _ _ _ he => mul_left_cancel he)
    have he := card_filter_add_card_filter_not (s := A) (fun x => u⁻¹*x ∈ delta U)
    omega
  have hs : (∑ _ ∈ A, U.card) ≤ ∑ x ∈ A, 2*(T x).card := by
    have ht := sum_le_sum (s := U) (fun u _ => h1 u)
    simp only [sum_const,smul_eq_mul,← mul_sum,card_filter] at ht
    rw [sum_comm] at ht
    simp only [T,sum_const,smul_eq_mul,← mul_sum,card_filter]
    rwa [Nat.mul_comm A.card U.card]
  obtain ⟨x,hx,hx'⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) hs
  have hn : x ∉ U := by
    intro hxu
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T x).card by omega)
    exact (mem_filter.mp hy).2 (mem_image.mpr
      ⟨(y,x),mem_product.mpr ⟨(mem_filter.mp hy).1,hxu⟩,rfl⟩)
  have h2 : (T x).card ≤ (delta (insert x U) \ delta U).card := by
    apply card_le_card_of_injOn (fun u => u⁻¹*x)
    · intro u hU
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(u,x),mem_product.mpr
        ⟨mem_insert_of_mem (mem_filter.mp hU).1,mem_insert_self _ _⟩,rfl⟩,(mem_filter.mp hU).2⟩
    · exact fun _ _ _ _ e => inv_injective (mul_right_cancel e)
  have h3 := card_sdiff_add_card_eq_card (delta_mono (subset_insert x U))
  exact ⟨x,hx,hn,by omega⟩

theorem greedy_delta (A : Finset G) {q : ℕ} (ha : 0 < A.card)
    (hq : q+1 ≤ A.card) (hb : 2*A.card ≤ q*(q+1)) :
    ∃ B ⊆ A, B.card = q+1 ∧ A.card ≤ 2*(delta B).card := by
  have go (i : ℕ) : ∃ U ⊆ A, U.card ≤ i+1 ∧
      (A.card ≤ 2*(delta U).card ∨ U.card = i+1 ∧ i*(i+1) ≤ 4*(delta U).card) := by
    induction i with
    | zero =>
      obtain ⟨x,hx⟩ := card_pos.mp ha
      exact ⟨{x},singleton_subset_iff.mpr hx,by simp,Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨U,hU,hc,hh⟩ := ih
      by_cases e : A.card ≤ 2*(delta U).card
      · exact ⟨U,hU,by omega,Or.inl e⟩
      obtain ⟨h1,h2⟩ := hh.resolve_left e
      obtain ⟨x,hx,hn,hi⟩ := delta_step (A := A) (U := U) (by omega) (by omega)
      refine ⟨insert x U,insert_subset hx hU,by rw [card_insert_of_notMem hn]; omega,Or.inr ?_⟩
      rw [card_insert_of_notMem hn,h1]
      exact ⟨rfl,by nlinarith⟩
  obtain ⟨U,hu,hc,hh⟩ := go q
  obtain ⟨B,h1,h2,h3⟩ := exists_subsuperset_card_eq hu hc hq
  have h4 := card_le_card (delta_mono h1)
  exact ⟨B,h2,h3,by omega⟩

/-- Two purely deterministic counting estimates. The high-difference family may
be taken to consist of the actual m-sets in each layer. -/
def DirectCounts (G : Type) [Group G] [DecidableEq G] (m : ℕ) : Prop :=
  (∃ (q R : ℕ) (F : Finset (Finset G)), q+1 ≤ m ∧ 2*m ≤ q*(q+1) ∧
    F.card * R^(q+1) ≤ 2^(m/8) ∧ (∀ Y ∈ F, Y.card ≤ R) ∧
    ∀ A : Finset G, A.card = m → (delta A).card ≤ 256*m → ∃ Y ∈ F, A ⊆ Y) ∧
  ∀ j ≤ m, 256 ≤ j → ∃ W : Finset (Finset G), W.card ≤ 2^layerCost m j ∧
    ∀ A : Finset G, A.card = m → j*m < (delta A).card → (delta A).card ≤ (j+1)*m → A ∈ W

theorem counts_cover {m : ℕ} (hm : 0 < m) (h : DirectCounts G m) :
    WitnessCover G m := by
  classical
  obtain ⟨⟨q,R,F,hq,hb,hF,hY,hlo⟩,hhi⟩ := h
  let W₀ := F.biUnion (powersetCard (q+1))
  have hw : W₀.card ≤ 2^layerCost m 0 := by
    have he (Y : Finset G) (hy : Y ∈ F) : (powersetCard (q+1) Y).card ≤ R^(q+1) := by
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hY Y hy) _)
    simpa [layerCost] using (card_biUnion_le_card_mul F _ _ he).trans hF
  have high (j : ℕ) : ∃ W : Finset (Finset G), W.card ≤ 2^layerCost m j ∧
      (256 ≤ j → j ≤ m → ∀ A : Finset G, A.card = m → j*m < (delta A).card →
        (delta A).card ≤ (j+1)*m → A ∈ W) := by
    by_cases e : 256 ≤ j ∧ j ≤ m
    · obtain ⟨W,hW,hW'⟩ := hhi j e.2 e.1
      exact ⟨W,hW,fun _ _ => hW'⟩
    · exact ⟨∅,by simp,fun x y => (e ⟨x,y⟩).elim⟩
  choose H hc he using high
  let W (j : ℕ) := (if j = 0 then W₀ else H j).filter (fun A => 4*layerCost m j ≤ (delta A).card)
  refine ⟨W,?_,?_⟩
  · intro j _
    refine ⟨(card_filter_le _ _).trans ?_,fun _ hx => (mem_filter.mp hx).2⟩
    split
    · subst j; exact hw
    · exact hc j
  intro A hA
  by_cases hl : (delta A).card ≤ 256*m
  · obtain ⟨Y,hy,hs⟩ := hlo A hA hl
    obtain ⟨B,hs',hB,hd⟩ := greedy_delta A (q := q) (by omega) (by omega) (by omega)
    refine ⟨0,Nat.zero_le _,B,mem_filter.mpr ⟨?_,?_⟩,hs'⟩
    · simp only [ite_true]
      exact mem_biUnion.mpr ⟨Y,hy,mem_powersetCard.mpr ⟨hs'.trans hs,hB⟩⟩
    · simp only [layerCost,zero_add,one_mul]; omega
  let j := ((delta A).card-1)/m
  have h1 : j*m < (delta A).card := by
    have ht := Nat.mul_div_le ((delta A).card-1) m
    rw [Nat.mul_comm m] at ht
    dsimp [j]; omega
  have h2 : (delta A).card ≤ (j+1)*m := by
    have ht := Nat.lt_div_mul_add (a := (delta A).card-1) hm
    rw [add_mul,one_mul]
    dsimp [j]; omega
  have h3 : 256 ≤ j := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    (show 256*m < (j+1)*m by omega))
  have h4 : j ≤ m := by
    have hv : (delta A).card ≤ m*m := card_image_le.trans_eq (by rw [card_product,hA])
    exact (Nat.lt_of_mul_lt_mul_right (h1.trans_le hv)).le
  refine ⟨j,h4,A,mem_filter.mpr ⟨?_,?_⟩,Finset.Subset.refl _⟩
  · rw [ite_eq_right (by omega)]
    exact he j h3 h4 A hA h1 h2
  unfold layerCost
  nlinarith [Nat.mul_le_mul_left (j+1) (Nat.mul_div_le m 8),
    Nat.mul_le_mul_right m (show 1 ≤ j by omega)]

theorem question12_6_of_direct_counts (h : ∀ n : ℕ, 1 ≤ n →
    DirectCounts (Tower n) (2^128 * Nat.log 2 (Nat.card (Tower n)))) : Question12_6 := by
  apply question12_6_of_cover
  intro n hn
  have ht := tower_scale n hn
  exact counts_cover (Nat.mul_pos (by decide) ((pow_pos (by decide : 0 < 2) _).trans_le ht)) (h n hn)

end PaperII.Families
