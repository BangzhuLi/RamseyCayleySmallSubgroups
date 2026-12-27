module

public import PaperII.Power.Layers

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G] [Fintype G]

def elems (T : Subgroup G) : Finset G := univ.image (fun x : T => (x:G))
@[simp] lemma elem_iff {T : Subgroup G} {x : G} : x ∈ elems T ↔ x ∈ T := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.property
  · intro h
    exact mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩

/-- The translate can depend on T. This direction produces t*z in X. -/
theorem dense_translate (T : Subgroup G) {X : Finset G} {D : ℕ} (hn : X.Nonempty)
    (hs : (cross (elems T) X).card ≤ D * X.card) :
    ∃ z : G, ∃ B : Finset T, (∀ t ∈ B, (t:G)*z ∈ X) ∧ Nat.card T ≤ D * B.card := by
  let s := (univ : Finset T) ×ˢ X
  let f : T × G → G := fun v => (v.1:G)⁻¹*v.2
  let U := cross (elems T) X
  have im (w) (hw : w ∈ s) : f w ∈ U :=
    mem_image.mpr ⟨((w.1:G),w.2),mem_product.mpr
      ⟨elem_iff.mpr w.1.property,(mem_product.mp hw).2⟩,rfl⟩
  obtain ⟨x,hx⟩ := hn
  have pos : U.Nonempty := ⟨_,im (1,x) (mem_product.mpr ⟨mem_univ _,hx⟩)⟩
  let fiber (z : G) := s.filter (fun w => f w = z)
  obtain ⟨z,_,hz⟩ := exists_max_image U (fun g => (fiber g).card) pos
  let B := (fiber z).image Prod.fst
  have eq (w) (hw : w ∈ fiber z) : (w.1:G)*z = w.2 := by
    rw [← (mem_filter.mp hw).2]
    exact mul_inv_cancel_left _ _
  have he : B.card = (fiber z).card := card_image_of_injOn (by
    intro w hw v hv e
    exact Prod.ext e ((eq w hw).symm.trans (by rw [e]; exact eq v hv)))
  refine ⟨z,B,?_,?_⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    rw [eq w hw]
    exact (mem_product.mp (mem_filter.mp hw).1).2
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ⟨x,hx⟩)
  calc
    _ = s.card := by simp [s,Nat.card_eq_fintype_card]
    _ = ∑ g ∈ U, (fiber g).card := by
      unfold fiber
      have e := sum_card_fiberwise_eq_card_filter s U f
      rw [filter_eq_self.mpr im] at e
      exact e.symm
    _ ≤ ∑ _g ∈ U, (fiber z).card := sum_le_sum hz
    _ = U.card * B.card := by rw [sum_const,smul_eq_mul,he]
    _ ≤ (D*X.card) * B.card := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

omit [Fintype G] in
lemma conj_pow (z a : G) (k : ℕ) : (z⁻¹*a*z)^k = z⁻¹*a^k*z := by
  induction k with
  | zero => group
  | succ k ih => rw [pow_succ,ih,pow_succ]; group

omit [Fintype G] in
lemma active_conj {T : Subgroup G} (h : (Nat.card T).Coprime 6)
    {a : T} (ha : a ≠ 1) (z : G) : Active (z⁻¹*(a:G)*z) := by
  have hd : orderOf (z⁻¹*(a:G)*z) ∣ Nat.card T := by
    rw [orderOf_dvd_iff_pow_eq_one,conj_pow,← T.coe_pow,pow_card_eq_one', T.coe_one]
    group
  refine ⟨fun e => ha (Subtype.ext ?_),Nat.Coprime.of_dvd_left hd h⟩
  change (a:G) = 1
  calc
    _ = z*(z⁻¹*(a:G)*z)*z⁻¹ := by group
    _ = 1 := by rw [e]; group

/- Collision calculation in the actual subgroup, written multiplicatively. -/
omit [Fintype G] in
lemma collision {T : Subgroup G} (ab : ∀ a b : T, Commute a b)
    (x y b c : T) (m : ℕ) (h : b*x^m = c*y^m) : c⁻¹*b = (x⁻¹*y)^m := by
  rw [(ab _ _).mul_pow,inv_pow]
  calc
    _ = c⁻¹*(b*x^m)*(x^m)⁻¹ := by group
    _ = _ := by rw [h,inv_mul_cancel_left]; exact (ab _ _).eq

theorem slice_card {T : Subgroup G} {X : Finset G}
    (hx : Admissible X) (ab : ∀ a b : T, Commute a b) (cp : (Nat.card T).Coprime 6)
    {z : G} {B : Finset T} (hz : ∀ t ∈ B, (t:G)*z ∈ X) :
    B.card^4 ≤ (Nat.card T)^3 := by
  let f : (B × B × B × B) → (T × T × T) :=
    fun ⟨x,b,c,d⟩ => (b.val*x.val^2,c.val*x.val^4,d.val*x.val^8)
  have inj : Function.Injective f := by
    rintro ⟨x,b,c,d⟩ ⟨y,e,k,l⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨h1,h2,h3⟩ := h
    have hd (p q : B) : Diff X (z⁻¹*((↑(p.val⁻¹*q.val)):G)*z) := by
      refine ⟨_,hz p p.property,_,hz q q.property,?_⟩
      rw [T.coe_mul,T.coe_inv]; group
    have line (p q : B) (m : ℕ) (hm : p.val*x.val^m = q.val*y.val^m) :
        Diff X ((z⁻¹*((↑(x.val⁻¹*y.val)):G)*z)^m) := by
      rw [conj_pow,← T.coe_pow,← collision ab _ _ _ _ m hm]
      exact hd q p
    have eq : x = y := by
      by_contra ne
      have non : x.val⁻¹*y.val ≠ 1 := fun e' => ne (Subtype.ext (inv_mul_eq_one.mp e'))
      exact hx _ (active_conj cp non z) (hd x y) (line b e 2 h1)
        (line c k 4 h2) (line d l 8 h3)
    subst y
    rw [show b = e from Subtype.ext (mul_right_cancel h1),
      show c = k from Subtype.ext (mul_right_cancel h2),
      show d = l from Subtype.ext (mul_right_cancel h3)]
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_prod, Fintype.card_coe, pow_succ, pow_zero,
    one_mul, mul_assoc, Nat.card_eq_fintype_card] using h

theorem abelian_cap {T : Subgroup G} {X : Finset G} {D : ℕ} (hn : X.Nonempty)
    (hx : Admissible X) (ab : ∀ a b : T, Commute a b) (cp : (Nat.card T).Coprime 6)
    (hs : (cross (elems T) X).card ≤ D*X.card) : Nat.card T ≤ D^4 := by
  obtain ⟨_,B,hz,hd⟩ := dense_translate T hn hs
  have hi := slice_card hx ab cp hz
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := T)) 3)
  calc
    Nat.card T * Nat.card T ^ 3 = Nat.card T ^ 4 := (pow_succ' _ 3).symm
    _ ≤ (D*B.card)^4 := Nat.pow_le_pow_left hd 4
    _ = D^4 * B.card^4 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hi

end PaperII.Power
