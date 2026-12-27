module

public import PaperII.Power.Parameters

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G] {X Y Z B : Finset G} {n j : ℕ}

def spread (U T : Finset G) :=
  ((U ×ˢ U) ×ˢ T).image (fun p => p.1.1 * p.1.2⁻¹ * p.2)

lemma spread_size (U T : Finset G) : (spread U T).card ≤ U.card*U.card*T.card :=
  card_image_le.trans (by rw [card_product,card_product])

theorem pack (hb : B.Nonempty) (hz : B ⊆ Z) (Y : Finset G) :
    ∃ T : Finset G, T.card * B.card ≤ (cross B Y).card ∧ Y ⊆ spread Z T := by
  let F := Y.powerset.filter fun T : Finset G => (T : Set G).PairwiseDisjoint (row B)
  have e : (∅ : Finset G) ∈ F := by simp [F]
  obtain ⟨T,hT,hm⟩ := exists_max_image F card ⟨_,e⟩
  obtain ⟨s,d⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp s
  refine ⟨T,?_,?_⟩
  · have un : T.biUnion (row B) ⊆ cross B Y := by
      intro g hg
      obtain ⟨t,ht,eg⟩ := mem_biUnion.mp hg
      exact row_subset (sub ht) eg
    apply le_trans _ (card_le_card un)
    rw [card_biUnion d]; unfold row; rw [sum_const_nat (m := B.card) (fun t _ => card_image_of_injective _ (origin_inj t))]
  intro y hy
  have ex : ∃ t ∈ T, ¬ Disjoint (row B y) (row B t) := by
    by_cases yy : y ∈ T
    · exact ⟨y,yy,not_disjoint_iff.mpr (by
        obtain ⟨g,hg⟩ := hb.image (fun x => x⁻¹*y)
        exact ⟨g,hg,hg⟩)⟩
    by_contra! he
    have hh : insert y T ∈ F := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hy sub),?_⟩
      rw [coe_insert]
      exact (Set.pairwiseDisjoint_insert_of_notMem yy).mpr ⟨d,he⟩
    have := hm _ hh
    rw [card_insert_of_notMem yy] at this
    omega
  obtain ⟨t,ht,he⟩ := ex
  obtain ⟨g,hg,eg⟩ := not_disjoint_iff.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  obtain ⟨a,ha,eq⟩ := mem_image.mp eg
  exact mem_image.mpr ⟨((x,a),t),mem_product.mpr
    ⟨mem_product.mpr ⟨hz hx,hz ha⟩,ht⟩,show x*a⁻¹*t = y by rw [mul_assoc,eq]; group⟩

variable [Fintype G]

def listings (G : Type*) [Fintype G] (k : ℕ) : Finset (Finset G) :=
  univ.powersetCard (min k (Fintype.card G))
def listCost (N k : ℕ) := N.choose (min k N)
lemma listings_cost (G : Type*) [Fintype G] (k : ℕ) :
    (listings G k).card = listCost (Fintype.card G) k := by
  rw [listings,card_powersetCard,card_univ,listCost]

lemma pad_centres {k : ℕ} (hb : B.Nonempty) (hz : B ⊆ Z)
    (size : (cross B Y).card ≤ k * B.card) :
    ∃ T ∈ listings G k, Y ⊆ spread Z T := by
  obtain ⟨T,ht,sub⟩ := pack hb hz Y
  have le := Nat.le_of_mul_le_mul_right (ht.trans size) (card_pos.mpr hb)
  obtain ⟨A,inc,sA,cA⟩ := exists_subsuperset_card_eq (subset_univ T)
    (le_min le (card_le_univ T)) (by rw [card_univ]; exact min_le_right _ _)
  exact ⟨A,mem_powersetCard.mpr ⟨sA,cA⟩,sub.trans
    (image_mono _ (product_subset_product Subset.rfl inc))⟩

def unpack (Z : Finset G) (t : CoverPair G) : CoverPair G :=
  (spread (spread Z t.1) t.2, spread Z t.1)
def forward (Z : Finset G) (j : ℕ) :=
  (listings G (8*j) ×ˢ listings G j).image (unpack Z)
def both (Z : Finset G) (j : ℕ) := forward Z j ∪ (forward Z j).image Prod.swap
def expense (N j : ℕ) := 2 * (listCost N (8*j) * listCost N j)
def outer (z j : ℕ) := z*z*(8*j)
def capSize (z j : ℕ) := max (outer z j) (outer z j * outer z j * j)

lemma forward_covers (hn : 0<n) (hx : X.card = n) (hy : Y.card = n)
    (h : (cross X Y).card ≤ j*n) (hb : B ⊆ X) (hz : B ⊆ Z) (big : n ≤ 8*B.card) :
    ∃ p ∈ forward Z j, X ⊆ p.1 ∧ Y ⊆ p.2 := by
  have sub : cross B Y ⊆ cross X Y := image_mono _ (product_subset_product hb Subset.rfl)
  have le : (cross B Y).card ≤ 8*j*B.card :=
    ((card_le_card sub).trans h).trans (by rw [mul_comm 8 j,mul_assoc]; exact Nat.mul_le_mul_left _ big)
  obtain ⟨T,t,ty⟩ := pad_centres (card_pos.mp (by omega)) hz le
  have le' : (cross Y X).card ≤ j*Y.card := by rw [hy]; exact (reverse_size X Y).trans h
  obtain ⟨V,v,vx⟩ := pad_centres (card_pos.mp (by omega)) ty le'
  exact ⟨_,mem_image.mpr ⟨(T,V),mem_product.mpr ⟨t,v⟩,rfl⟩,vx,ty⟩

def Seed (X Y Z : Finset G) (n : ℕ) : Prop :=
  ∃ B : Finset G, B ⊆ Z ∧ n ≤ 8*B.card ∧ (B ⊆ X ∨ B ⊆ Y)

theorem both_covers (hn : 0<n) (hx : X.card = n) (hy : Y.card = n)
    (h : (cross X Y).card ≤ j*n) (seed : Seed X Y Z n) :
    ∃ p ∈ both Z j, X ⊆ p.1 ∧ Y ⊆ p.2 := by
  obtain ⟨B,hz,big,hb|hb⟩ := seed
  · obtain ⟨p,e,x,y⟩ := forward_covers hn hx hy h hb hz big
    exact ⟨p,mem_union_left _ e,x,y⟩
  · obtain ⟨p,e,y,x⟩ := forward_covers hn hy hx ((reverse_size X Y).trans h) hb hz big
    exact ⟨p.swap,mem_union_right _ (mem_image_of_mem _ e),x,y⟩

lemma both_cost (Z : Finset G) (j : ℕ) : (both Z j).card ≤ expense (Fintype.card G) j := by
  have e : (forward Z j).card ≤ listCost (Fintype.card G) (8*j)*listCost (Fintype.card G) j :=
    card_image_le.trans (by rw [card_product,listings_cost,listings_cost])
  rw [expense,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add e (card_image_le.trans e))

lemma both_cap {z : ℕ} (he : Z.card ≤ z) {p : CoverPair G} (hp : p ∈ both Z j) :
    p.1.card ≤ capSize z j ∧ p.2.card ≤ capSize z j := by
  have f (q : CoverPair G) (hq : q ∈ forward Z j) :
      q.1.card ≤ capSize z j ∧ q.2.card ≤ capSize z j := by
    obtain ⟨⟨T,V⟩,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨hT,hV⟩ := mem_product.mp hs
    have lt : T.card ≤ 8*j := (mem_powersetCard.mp hT).2.le.trans (min_le_left _ _)
    have lv : V.card ≤ j := (mem_powersetCard.mp hV).2.le.trans (min_le_left _ _)
    have a : (spread Z T).card ≤ outer z j := (spread_size _ _).trans
      (Nat.mul_le_mul (Nat.mul_le_mul he he) lt)
    exact ⟨((spread_size (spread Z T) V).trans
      (Nat.mul_le_mul (Nat.mul_le_mul a a) lv)).trans (le_max_right _ _),a.trans (le_max_left _ _)⟩
  rcases mem_union.mp hp with u|u
  · exact f p u
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp u
    exact (f q hq).symm

end PaperII.Power
