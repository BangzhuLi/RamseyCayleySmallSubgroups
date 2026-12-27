module

public import PaperII.Power.Match
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G]

def Diff (A : Finset G) (g : G) := ∃ x ∈ A, ∃ y ∈ A, x⁻¹*y = g
def Bad (c : G → Bool) (A : Finset G) :=
  ∃ i : Bool, ∀ g, Diff A g → g ≠ 1 → c g = i
def Admissible (A : Finset G) := ∀ g, Active g →
  Diff A g → Diff A (g^2) → Diff A (g^4) → Diff A (g^8) → False
def cross (X Y : Finset G) := (X ×ˢ Y).image (fun p => p.1⁻¹ * p.2)
def Mono (c : G → Bool) (D : Finset G) := ∃ i, ∀ g ∈ D, c g = i
def Good (n : ℕ) (c : G → Bool) :=
  ∀ X Y : Finset G, X.card = n → Y.card = n → Disjoint X Y →
    Admissible X → ¬ Mono c (cross X Y)

lemma admissible_of_bad {c : G → Bool} {A X : Finset G} (h : Restricted c)
    (hb : Bad c A) (hs : X ⊆ A) : Admissible X := by
  obtain ⟨i,hi⟩ := hb
  have ht (g : G) (hd : Diff X g) (ha : Active g) : c g = i := by
    obtain ⟨x,hx,y,hy,rfl⟩ := hd
    exact hi _ ⟨x,hs hx,y,hs hy,rfl⟩ ha.1
  intro g hg h1 h2 h4 h8
  have a := active_sq hg
  have b := active_sq a
  have d := active_sq b
  rw [← pow_mul] at b
  rw [← pow_mul, ← pow_mul] at d
  exact h g hg ⟨(ht _ h1 hg).trans (ht _ h2 a).symm,
    (ht _ h2 a).trans (ht _ h4 b).symm,(ht _ h4 b).trans (ht _ h8 d).symm⟩

/-- The new colouring need agree with the old one only across the chosen cut. -/
theorem exclude_cut {n : ℕ} {c d : G → Bool} {A : Finset G} (ok : Good n c)
    (r : Restricted d) (hb : Bad d A) {U V : Finset G} (hu : U ⊆ A)
    (hv : V ⊆ A) (hd : Disjoint U V) (nu : n ≤ U.card) (nv : n ≤ V.card)
    (same : ∀ x ∈ U, ∀ y ∈ V, c (x⁻¹*y) = d (x⁻¹*y)) : False := by
  obtain ⟨X,hX,eX⟩ := exists_subset_card_eq nu
  obtain ⟨Y,hY,eY⟩ := exists_subset_card_eq nv
  apply ok X Y eX eY (hd.mono hX hY) (admissible_of_bad r hb (hX.trans hu))
  obtain ⟨i,hi⟩ := hb
  refine ⟨i,?_⟩
  intro g hg
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hg
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have a := hX hx
  have b := hY hy
  change c (x⁻¹*y) = i
  rw [same x a y b]
  exact hi _ ⟨x,hu a,y,hv b,rfl⟩ (fun e =>
    disjoint_left.mp hd a ((inv_mul_eq_one.mp e).symm ▸ b))

theorem original {n : ℕ} {c : G → Bool} (ok : Good n c) (r : Restricted c)
    {A : Finset G} (hb : Bad c A) : A.card < 2*n := by
  by_contra! h
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq (show n ≤ A.card by omega)
  exact exclude_cut ok r hb hu (sdiff_subset (s := A) (t := U)) (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)
    he.ge (by rw [card_sdiff_of_subset hu]; omega) (by intros; rfl)

def Smooth (H : Subgroup G) := ∃ a b : ℕ, Nat.card H = 2^a * 3^b
lemma active_out {g : G} {H : Subgroup G} (hg : Active g) (h : Smooth H) :
    g ∉ H := by
  intro he
  obtain ⟨a,b,hab⟩ := h
  have dv : orderOf g ∣ Nat.card H := by
    have e := pow_card_eq_one' (x := (⟨g,he⟩ : H))
    apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa only [Subgroup.coe_pow,Subgroup.coe_one] using congrArg (fun x : H => (x : G)) e
  rw [hab] at dv
  have h3 := Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) hg.2
  exact hg.1 (orderOf_eq_one_iff.mp (((odd2 hg).pow_right a).mul_right
    (h3.pow_right b) |>.eq_one_of_dvd dv))

/-- A prescription is an ambient function restricted to H. Values elsewhere
and at 1 are ignored in all bad-set tests. -/
def patch (H : Subgroup G) (c p : G → Bool) (g : G) :=
  if g ∈ H then p g else c g
lemma symm_patch {c p : G → Bool} (H : Subgroup G) (hc : Symm c)
    (hp : ∀ g ∈ H, p g⁻¹ = p g) : Symm (patch H c p) := by
  intro g
  by_cases h : g ∈ H
  · simp [patch,h,H.inv_mem h,hp g h]
  · simp [patch,h,hc g]
lemma restricted_patch {c : G → Bool} (p : G → Bool) {H : Subgroup G}
    (r : Restricted c) (h : Smooth H) : Restricted (patch H c p) := by
  intro g hg
  have h2 := active_sq hg
  have h4 : Active (g^4) := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul]; exact active_sq h2
  have h8 : Active (g^8) := by rw [show (8:ℕ) = 4*2 by rfl, pow_mul]; exact active_sq h4
  simpa only [patch, ite_eq_right (active_out hg h), ite_eq_right (active_out h2 h),
    ite_eq_right (active_out h4 h), ite_eq_right (active_out h8 h)] using r _ hg

variable [Fintype G]
def maximumOn (H : Subgroup G) (c : G → Bool) : ℕ :=
  (univ.filter fun A : Finset G => (∀ g ∈ A, g ∈ H) ∧ Bad c A).sup card
def maximum (c : G → Bool) := maximumOn ⊤ c

lemma maximumOn_le_iff {H : Subgroup G} {c : G → Bool} {t : ℕ} :
    maximumOn H c ≤ t ↔ ∀ A : Finset G, (∀ g ∈ A, g ∈ H) → Bad c A → A.card ≤ t := by
  simp [maximumOn,Finset.sup_le_iff]

lemma maximum_lt_iff {c : G → Bool} {t : ℕ} (ht : 0 < t) :
    maximum c < t ↔ ∀ A, Bad c A → A.card < t := by
  have h (k : ℕ) : k < t ↔ k ≤ t-1 := by omega
  simp only [maximum,h,maximumOn_le_iff,Subgroup.mem_top,implies_true,true_implies]

/-- zH, not Hz. No normality assumption. -/
def part (H : Subgroup G) (A : Finset G) (z : G) := A.filter (fun y => z⁻¹*y ∈ H)
lemma part_bound {c p : G → Bool} {H : Subgroup G} {A : Finset G}
    (hb : Bad (patch H c p) A) (z : G) : (part H A z).card ≤ maximumOn H p := by
  let B := (part H A z).image (fun y => z⁻¹*y)
  have he : B.card = (part H A z).card := card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  rw [← he]
  apply maximumOn_le_iff.mp (le_refl (maximumOn H p)) B
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hx).2
  obtain ⟨i,hi⟩ := hb
  refine ⟨i,?_⟩
  rintro _ ⟨a,ha,b,hb',rfl⟩ hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  obtain ⟨ax,tx⟩ := mem_filter.mp hx
  obtain ⟨ay,ty⟩ := mem_filter.mp hy
  have e : (z⁻¹*x)⁻¹*(z⁻¹*y) = x⁻¹*y := by group
  have d := hi _ ⟨x,ax,y,ay,e.symm⟩ hn
  rwa [patch, ite_eq_left (H.mul_mem (H.inv_mem tx) ty)] at d

def ClosedCut (H : Subgroup G) (A U : Finset G) :=
  ∀ x ∈ U, ∀ y ∈ A, x⁻¹*y ∈ H → y ∈ U

theorem prescribed {n : ℕ} {c : G → Bool} (hn : 0 < n) (ok : Good n c)
    (r : Restricted c) {H : Subgroup G} (h : Smooth H) (p : G → Bool)
    {A : Finset G} (hb : Bad (patch H c p) A) :
    A.card < max (3*n) (maximumOn H p + n) := by
  by_contra! ha
  obtain ⟨a,b⟩ := max_le_iff.mp ha
  have cut (U : Finset G) (hu : U ⊆ A) (cl : ClosedCut H A U)
      (nu : n ≤ U.card) : (A \ U).card < n := by
    by_contra! nv
    apply exclude_cut ok (restricted_patch p r h) hb hu sdiff_subset (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1) nu nv
    intro x hx y hy
    obtain ⟨ay,ny⟩ := mem_sdiff.mp hy
    unfold patch
    rw [ite_eq_right (fun e => ny (cl x hx y ay e))]
  have partsmall (z : G) : (part H A z).card < n := by
    by_contra! nh
    have sub : part H A z ⊆ A := filter_subset _ _
    have cl : ClosedCut H A (part H A z) := by
      intro x hx y hy hxy
      refine mem_filter.mpr ⟨hy,?_⟩
      have := H.mul_mem (mem_filter.mp hx).2 hxy
      simpa [mul_assoc] using this
    have h1 := cut _ sub cl nh
    rw [card_sdiff_of_subset sub] at h1
    have h2 := part_bound hb z
    omega
  let F := A.powerset.filter fun U => ClosedCut H A U ∧ n ≤ U.card
  have na : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    fun _ _ _ hy _ => hy, by omega⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image F card ⟨_,na⟩
  obtain ⟨hs,cl,nu⟩ := mem_filter.mp hU
  have su := mem_powerset.mp hs
  have small := cut U su cl nu
  rw [card_sdiff_of_subset su] at small
  obtain ⟨z,hz⟩ := card_pos.mp (hn.trans_le nu)
  let V := U \ part H A z
  have lt : V.card < U.card := card_lt_card ⟨sdiff_subset,
    fun sub => (mem_sdiff.mp (sub hz)).2 (mem_filter.mpr ⟨su hz,by simp⟩)⟩
  have cv : ClosedCut H A V := by
    intro x hx y hy hxy
    obtain ⟨ux,nx⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨cl x ux y hy hxy,fun ey => nx (mem_filter.mpr ⟨su ux,?_⟩)⟩
    have := H.mul_mem (mem_filter.mp ey).2 (H.inv_mem hxy)
    simpa [mul_assoc] using this
  have nv : n ≤ V.card := by
    have l := le_card_sdiff (part H A z) U
    have q := partsmall z
    unfold V
    omega
  exact lt.not_ge (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans su),cv,nv⟩))

def Successful (n : ℕ) (c : G → Bool) :=
  maximum c < 2*n ∧ ∀ H : Subgroup G, Smooth H → ∀ p : G → Bool,
    (∀ g ∈ H, p g⁻¹ = p g) →
    Symm (patch H c p) ∧ maximum (patch H c p) < max (3*n) (maximumOn H p+n)

theorem uniform_event (M : Matching G) (w : Bits M) {n : ℕ} (hn : 0 < n)
    (ok : Good n (colour M w)) : Successful n (colour M w) := by
  have r := four_powers M w
  refine ⟨(maximum_lt_iff (by omega)).mpr (fun _ => original ok r),?_⟩
  intro H h p hp
  exact ⟨symm_patch H (symmetric M w) hp,
    (maximum_lt_iff (by omega)).mpr (fun _ => prescribed hn ok r h p)⟩
end PaperII.Power
