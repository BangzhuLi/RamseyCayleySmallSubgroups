module

public import PaperII.Power.Conclusion

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
universe v

/- Adapted from the project R03-B01 Checks, greedy witness section. -/
/-- Every point of an endpoint sees distinct origin labels. -/
theorem origin_inj {G : Type*} [Group G] (y : G) :
    Function.Injective (fun a : G => a⁻¹*y) := by
  intro a b h
  exact inv_injective (mul_right_cancel h)

section Witness
variable {G : Type*} [Group G] [DecidableEq G]

/-- Double count pairs with a previously unseen difference. -/
theorem gain (P Y D : Finset G) (hp : P.Nonempty) (h : 2*D.card < Y.card) :
    ∃ y ∈ Y, P.card < 2 * (P.filter fun x => x⁻¹*y ∉ D).card := by
  have row (x : G) : Y.card < 2 * (Y.filter fun y => x⁻¹*y ∉ D).card := by
    have a : (Y.filter fun y => x⁻¹*y ∈ D).card ≤ D.card :=
      card_le_card_of_injOn (fun y => x⁻¹*y)
        (fun _ hy => (mem_filter.mp hy).2)
        (fun _ _ _ _ e => mul_left_cancel e)
    have c := card_filter_add_card_filter_not (s := Y) (fun y => x⁻¹*y ∈ D)
    omega
  have s := sum_lt_sum_of_nonempty hp (fun x _ => row x)
  rw [sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum] at s
  have swap : (∑ x ∈ P, (Y.filter fun y => x⁻¹*y ∉ D).card) =
      ∑ y ∈ Y, (P.filter fun x => x⁻¹*y ∉ D).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
  rw [swap, Finset.mul_sum] at s
  apply exists_lt_of_sum_lt
  rw [sum_const, smul_eq_mul]
  exact s

/-- Complete greedy witness with an arbitrary stopping budget. -/
theorem build (P Y : Finset G) (hp : P.Nonempty) (i : ℕ) :
    ∃ W D : Finset G, W ⊆ Y ∧ W.card ≤ i ∧
      (∀ g ∈ D, ∃ x ∈ P, ∃ y ∈ W, x⁻¹*y = g) ∧
      (Y.card ≤ 2*D.card ∨ i * P.card ≤ 2*D.card) := by
  induction i with
  | zero => exact ⟨∅,∅,empty_subset _,by simp, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨W,D,hw,hi,hd,ha⟩ := ih
    by_cases h : Y.card ≤ 2*D.card
    · exact ⟨W,D,hw,by omega,hd,Or.inl h⟩
    obtain ⟨y,hy,hy'⟩ := gain P Y D hp (lt_of_not_ge h)
    let fresh := P.filter (fun x => x⁻¹*y ∉ D)
    let U := fresh.image (fun x => x⁻¹*y)
    have hu : U.card = fresh.card := card_image_of_injective _ (origin_inj y)
    have dis : Disjoint D U := by
      apply disjoint_left.mpr
      intro g hg hg'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg'
      exact (mem_filter.mp hx).2 hg
    refine ⟨insert y W, D ∪ U, insert_subset hy hw, (card_insert_le _ _).trans
      (Nat.succ_le_succ hi), ?_, Or.inr ?_⟩
    · intro g hg
      rcases mem_union.mp hg with h1 | h2
      · obtain ⟨x,hx,z,hz,rfl⟩ := hd g h1
        exact ⟨x,hx,z,mem_insert_of_mem hz,rfl⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h2
        exact ⟨x,(mem_filter.mp hx).1,y,mem_insert_self _ _,rfl⟩
    · rw [card_union_of_disjoint dis, hu, Nat.succ_mul]
      change P.card < 2 * fresh.card at hy'
      omega

theorem cross_witness (P Y : Finset G) (hp : P.Nonempty)
    (hv : Y.card ≤ P.card * P.card) :
    ∃ W D : Finset G, W ⊆ Y ∧ W.card ≤ P.card ∧
      (∀ g ∈ D, ∃ x ∈ P, ∃ y ∈ W, x⁻¹*y = g) ∧ Y.card ≤ 2*D.card := by
  obtain ⟨W,D,hw,hi,hd,ha⟩ := build P Y hp P.card
  exact ⟨W,D,hw,hi,hd,by omega⟩
end Witness

variable {G : Type v} [Group G] {X Y : Finset G} {n u : ℕ}

lemma no_one (hd : Disjoint X Y) : 1 ∉ cross X Y := by
  intro h
  obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact disjoint_left.mp hd hx ((inv_mul_eq_one.mp he).symm ▸ hy)

lemma layer_index (hx : X.card = n) (hy : Y.card = n) (hn : 0 < n) :
    ∃ j ∈ Icc 1 n, (cross X Y).card ≤ j*n ∧ j*n ≤ 2*(cross X Y).card ∧
      (j-1)*n < (cross X Y).card := by
  let d := (cross X Y).card
  have up : d ≤ n*n := by
    apply card_image_le.trans
    rw [card_product,hx,hy]
  obtain ⟨x,hx'⟩ := card_pos.mp (hx.symm ▸ hn : 0 < X.card)
  have lo : n ≤ d := by
    rw [← hy]
    exact card_le_card_of_injOn (fun y => x⁻¹*y)
      (fun y h => mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx',h⟩,rfl⟩)
      (fun _ _ _ _ h => mul_left_cancel h)
  have ex : ∃ j : ℕ, d ≤ j*n := ⟨_,up⟩
  let j := Nat.find ex
  have hj : j ≤ n := Nat.find_min' ex up
  have hj' : d ≤ j*n := Nat.find_spec ex
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hj'; omega)
  have low : (j-1)*n < d := lt_of_not_ge (Nat.find_min ex (by unfold j at *; omega))
  refine ⟨j,mem_Icc.mpr ⟨hj0,hj⟩,hj',?_,low⟩
  change j*n ≤ 2*d
  rw [Nat.sub_mul,one_mul] at low
  omega

/-- A deterministic list of pairs of covers. At large j one may take
the exact pairs themselves. The binomial cost then reduces to one per pair. -/
abbrev CoverPair (G : Type v) := Finset G × Finset G
def fee (v : ℕ) (p : CoverPair G) : ℕ :=
  p.1.card.choose v * p.2.card.choose v

def requests (v : ℕ) (p : CoverPair G) : Finset (Finset G) :=
  ((p.1.powersetCard v) ×ˢ (p.2.powersetCard v)).image (fun w => cross w.1 w.2)
lemma req_bound (v : ℕ) (p : CoverPair G) : (requests v p).card ≤ fee v p := by
  apply card_image_le.trans
  rw [card_product,card_powersetCard,card_powersetCard]
  exact le_rfl

structure LayerCovers (G : Type v) [Group G] (n u : ℕ) where
  vtx : ℕ
  pos : 0 < vtx
  short : vtx ≤ n
  enough : n ≤ vtx*vtx
  families : ℕ → Finset (CoverPair G)
  cost : ∀ j ∈ Icc 1 n,
     ((∑ p ∈ families j, fee (if j < u then vtx else n) p : ℕ) : ℝ) ≤
       2 ^ ((((if j < u then 1 else j : ℕ) * n : ℕ) : ℝ) / 8)
  contains : ∀ j ∈ Icc 1 n, ∀ X Y : Finset G, X.card = n → Y.card = n →
    Disjoint X Y → Admissible X → (j-1)*n < (cross X Y).card →
    (cross X Y).card ≤ j*n → ∃ p ∈ families j, X ⊆ p.1 ∧ Y ⊆ p.2

lemma short_request {v : ℕ} (hv : 0 < v) (hvn : v ≤ n) (hnv : n ≤ v*v)
    (hx : X.card = n) (hy : Y.card = n) {p : CoverPair G}
    (sub : X ⊆ p.1) (sub' : Y ⊆ p.2) :
    ∃ D ∈ requests v p, D ⊆ cross X Y ∧ n ≤ 2*D.card := by
  obtain ⟨P,hP,eP⟩ := exists_subset_card_eq (hvn.trans hx.ge)
  obtain ⟨W,D,hw,hc,hit,lo⟩ := cross_witness P Y
    (card_pos.mp (by omega)) (by rw [hy,eP]; exact hnv)
  obtain ⟨Q,hW,hQ,eQ⟩ := exists_subsuperset_card_eq hw (hc.trans eP.le) (hvn.trans hy.ge)
  refine ⟨cross P Q,mem_image.mpr ⟨(P,Q), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨hP.trans sub,eP⟩, mem_powersetCard.mpr
    ⟨hQ.trans sub',eQ⟩⟩,rfl⟩,?_,?_⟩
  · exact image_mono _ (product_subset_product hP hQ)
  · have ss : D ⊆ cross P Q := by
      intro g hg
      obtain ⟨x,hx',y,hy',e⟩ := hit _ hg
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx',hW hy'⟩,e⟩
    exact hy.ge.trans (lo.trans (Nat.mul_le_mul_left _ (card_le_card ss)))

def toCatalogue (A : LayerCovers G n u) : Catalogue G n u where
  lists j := ((A.families j).biUnion (requests (if j < u then A.vtx else n))).filter
    fun D => 1 ∉ D ∧ (if j < u then 1 else j)*n ≤ 2*D.card
  size := by
    intro j hj
    apply le_trans _ (A.cost j hj)
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => req_bound _ p)))
  legal := fun _ _ _ h => (mem_filter.mp h).2
  covers := by
    intro X Y hx hy hd ha
    obtain ⟨j,hj,up,low,prev⟩ := layer_index hx hy (A.pos.trans_le A.short)
    obtain ⟨p,hp,sub,sub'⟩ := A.contains j hj X Y hx hy hd ha prev up
    refine ⟨j,hj,?_⟩
    by_cases hj' : j < u
    · obtain ⟨D,hD,sD,dD⟩ := short_request A.pos A.short A.enough hx hy sub sub'
      simp only [ite_eq_left hj',one_mul]
      exact ⟨D,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,hp,hD⟩,fun he => no_one hd (sD he),dD⟩,sD⟩
    · simp only [ite_eq_right hj']
      refine ⟨cross X Y,mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,?_⟩,no_one hd,low⟩,Subset.rfl⟩
      exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨mem_powersetCard.mpr ⟨sub,hx⟩,
        mem_powersetCard.mpr ⟨sub',hy⟩⟩,rfl⟩

def CoverBound : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → Nonempty (LayerCovers G ⌈C*scale G⌉₊ u)

theorem catalogues_of_covers (a : CoverBound.{v}) : Catalogues.{v} := by
  obtain ⟨C,h,u,hu,stage⟩ := a
  refine ⟨C,h,u,hu,?_⟩
  intro c hc
  obtain ⟨N,hN⟩ := stage c hc
  refine ⟨N,?_⟩
  intro G _ _ hg hn
  exact (hN G hg hn).map toCatalogue

theorem simultaneous_prescriptions_of_covers (a : CoverBound.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_catalogues (catalogues_of_covers a)
theorem two_primes_of_covers (a : CoverBound.{v}) : TwoPrimes.{v} :=
  two_primes_of_catalogues (catalogues_of_covers a)

end PaperII.Power
