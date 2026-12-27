module

public import PaperII.Power.Thin

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G] {n d m : ℕ}

structure Process (n d : ℕ) where
  v : ℕ
  q : ℕ
  r : ℕ
  a : ℕ
  hv : 0 < v
  vn : v ≤ n
  vd : v ≤ d
  hr : 0 < r
  rq : r ≤ q
  cost : (2*d-v)^q*n ≤ d^q*2^(q-r)
  cap : q*v ≤ a*r

def countThin (b : Process n d) (m : ℕ) := m.choose b.v * (m*m)^b.q

def narrowed (b : Process n d) (U V : Finset G) : Finset (Finset G) :=
  ((U.powersetCard b.v).biUnion (fun P =>
    (univ : Finset (Fin b.q → ↥(cross U V))).image
      (fun f => candidates V P (fun i => (f i).val) b.r))).filter (fun Z => Z.card ≤ b.a)

lemma narrow_card (b : Process n d) {U V : Finset G} (hu : U.card ≤ m) (hv : V.card ≤ m) :
    (narrowed b U V).card ≤ countThin b m := by
  have e : (cross U V).card ≤ m*m :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hu hv)
  apply (card_filter_le _ _).trans
  apply le_trans (b := (U.powersetCard b.v).card * (m*m)^b.q)
  · apply card_biUnion_le_card_mul
    intro P _
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left e _
  · rw [card_powersetCard]; exact Nat.mul_le_mul_right _ (Nat.choose_le_choose b.v hu)

theorem narrow_covers (b : Process n d) {U V X Y : Finset G}
    (hu : X ⊆ U) (hv : Y ⊆ V) (hx : X.card = n) (hy : Y.card = n)
    (hd : (cross X Y).card ≤ d) :
    ∃ Z ∈ narrowed b U V, Y ⊆ Z := by
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq (b.vn.trans hx.ge)
  have small : cross P Y ⊆ cross X Y := image_mono _ (product_subset_product hp Subset.rfl)
  obtain ⟨f,hf,hit⟩ := all_hit (P := P) (Y := Y) (q := b.q) (r := b.r)
    (card_pos.mp (ep.symm ▸ b.hv)) (card_pos.mp (hy.symm ▸ (b.hv.trans_le b.vn)))
    ((card_le_card small).trans hd) (ep.le.trans b.vd) b.rq (by rw [ep,hy]; exact b.cost)
  have inc : cross X Y ⊆ cross U V := image_mono _ (product_subset_product hu hv)
  let ff : Fin b.q → ↥(cross U V) := fun i => ⟨f i,inc (small (hf i))⟩
  refine ⟨candidates V P f b.r,mem_filter.mpr ⟨?_,?_⟩,fun y ey => mem_filter.mpr ⟨hv ey,hit y ey⟩⟩
  · exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨hp.trans hu,ep⟩,
      mem_image.mpr ⟨ff,mem_univ _,rfl⟩⟩
  · exact Nat.le_of_mul_le_mul_right ((candidates_bound V P f b.r).trans
      (by rw [ep]; exact b.cap)) b.hr

lemma reverse_size (X Y : Finset G) : (cross Y X).card ≤ (cross X Y).card := by
  apply card_le_card_of_injOn (fun z => z⁻¹)
  · intro z hz
    obtain ⟨⟨y,x⟩,e,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(mem_product.mp e).2,(mem_product.mp e).1⟩,
      by simp⟩
  · exact inv_injective.injOn

/-- From one cover of both sides, form a public family of smaller covers. -/
def refinePair (b : Process n d) (p : CoverPair G) :=
  (narrowed b p.2 p.1) ×ˢ (narrowed b p.1 p.2)

theorem refine_small (b : Process n d) {p : CoverPair G}
    (h : p.1.card ≤ m ∧ p.2.card ≤ m) :
    (refinePair b p).card ≤ (countThin b m)^2 := by
  rw [refinePair,card_product,pow_two]
  exact Nat.mul_le_mul (narrow_card b h.2 h.1) (narrow_card b h.1 h.2)

theorem refine_covers (b : Process n d) {p : CoverPair G} {X Y : Finset G}
    (hu : X ⊆ p.1) (hv : Y ⊆ p.2) (hx : X.card = n) (hy : Y.card = n)
    (hd : (cross X Y).card ≤ d) :
    ∃ Z ∈ refinePair b p, X ⊆ Z.1 ∧ Y ⊆ Z.2 := by
  obtain ⟨x,ex,sx⟩ := narrow_covers b hv hu hy hx ((reverse_size X Y).trans hd)
  obtain ⟨y,ey,sy⟩ := narrow_covers b hu hv hx hy hd
  exact ⟨(x,y),mem_product.mpr ⟨ex,ey⟩,sx,sy⟩

def feeBound (a v : ℕ) := (a.choose v)^2
omit [Group G] in
lemma pay {F : Finset (CoverPair G)} {l a : ℕ} (v : ℕ) (sz : F.card ≤ l)
    (cap : ∀ p ∈ F, p.1.card ≤ a ∧ p.2.card ≤ a) :
    (∑ p ∈ F, fee v p) ≤ l * feeBound a v := by
  calc
    _ ≤ ∑ _p ∈ F, feeBound a v := by
      apply sum_le_sum
      intro p hp
      rw [feeBound,pow_two]
      exact Nat.mul_le_mul (Nat.choose_le_choose v (cap p hp).1)
        (Nat.choose_le_choose v (cap p hp).2)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ sz

lemma refined_pay (b : Process n d) {F : Finset (CoverPair G)} {l : ℕ}
    (sz : F.card ≤ l) (cap : ∀ p ∈ F, p.1.card ≤ m ∧ p.2.card ≤ m) :
    (∑ p ∈ F.biUnion (refinePair b), fee n p) ≤
      l * (countThin b m)^2 * feeBound b.a n := by
  apply pay
  · exact (card_biUnion_le_card_mul F _ _ (fun p h => refine_small b (cap p h))).trans
      (Nat.mul_le_mul_right _ sz)
  · intro p h
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp h
    obtain ⟨a,c⟩ := mem_product.mp hq
    exact ⟨(mem_filter.mp a).2,(mem_filter.mp c).2⟩

end PaperII.Power
