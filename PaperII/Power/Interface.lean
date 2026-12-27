module

public import PaperII.Power.Assembly

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G] [Fintype G]

theorem coords_exact (M : Matching G) (v : Finset G) :
    v ∈ coords M ↔ v ∉ M.S ∧ ∃ g : G, g ≠ 1 ∧ orb g = v := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    by_cases e : orb g ∈ M.S
    · rw [key,ite_eq_left e]
      obtain ⟨x,hx,he⟩ := sq_live (M.valid _ e).1
      exact ⟨(M.valid _ e).2,x,hx.1,he⟩
    · rw [key,ite_eq_right e]
      exact ⟨e,g,(mem_erase.mp hg).1,rfl⟩
  · rintro ⟨h,g,hg,rfl⟩
    exact mem_image.mpr ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩,by simp [key,h]⟩

theorem read_bit (M : Matching G) (w : Bits M) (v : ↥(coords M)) :
    paint M w v.val = w v := by
  simp [paint,key,(coords_exact M _).mp v.property |>.1,bit,v.property]

theorem faithful (M : Matching G) {w w' : Bits M}
    (h : ∀ g, g ≠ 1 → colour M w g = colour M w' g) : w = w' := by
  funext v
  obtain ⟨g,hg,eg⟩ := ((coords_exact M _).mp v.property).2
  rw [← read_bit M w v,← read_bit M w' v,← eg]
  exact h g hg

/-- Uniform coordinates: any fixed assignment on B occurs on exactly 2^(-|B|)
of the sample space, with the denominator cleared. -/
theorem independent_coordinates (M : Matching G) (B : Finset ↥(coords M)) (a : Bits M) :
    (univ.filter (fun w : Bits M => ∀ i ∈ B, w i = a i)).card * 2^B.card =
      Fintype.card (Bits M) := by
  let S := univ.filter (fun w : Bits M => ∀ i ∈ B, w i = a i)
  let f : ↥S → (↥(Bᶜ) → Bool) := fun w i => w.val i.val
  have sur : Function.Surjective f := by
    intro g
    let w : Bits M := fun i => if h : i ∈ B then a i else g ⟨i,mem_compl.mpr h⟩
    have hw : w ∈ S := mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [w,hi]⟩
    refine ⟨⟨w,hw⟩,?_⟩
    funext i
    simp [f,w,mem_compl.mp i.property]
  apply le_antisymm
  · exact free_coordinates B S (fun _ p _ q i h =>
      ((mem_filter.mp p).2 i h).trans ((mem_filter.mp q).2 i h).symm)
  have e := Fintype.card_le_of_surjective f sur
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_compl,Fintype.card_coe S] at e
  apply le_trans _ (Nat.mul_le_mul_right _ e)
  rw [← pow_add,Nat.sub_add_cancel (by simpa using card_le_univ B)]
  simp [Bits]

def embed (H : Subgroup G) (A : Finset H) : Finset G := A.image (fun x : H => (x:G))

omit [Fintype G] in
lemma embed_bad (H : Subgroup G) (p : G → Bool) (A : Finset H) :
    Bad p (embed H A) ↔ Bad (fun g : H => p g) A := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩ hn
    apply h
    · exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,rfl⟩
    · exact fun e => hn (Subtype.ext e)
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩ hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h _ ⟨x,hx,y,hy,rfl⟩ (fun e => hn (congrArg Subtype.val e))

theorem maximumOn_eq (H : Subgroup G) (p : G → Bool) :
    maximumOn H p = maximum (fun g : H => p g) := by
  have size (A : Finset H) : (embed H A).card = A.card :=
    card_image_of_injective _ Subtype.val_injective
  apply le_antisymm
  · apply maximumOn_le_iff.mpr
    intro X hh hb
    let A := (univ : Finset H).filter (fun x : H => (x:G) ∈ X)
    have e : embed H A = X := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hy).2
      · intro h
        exact mem_image.mpr ⟨⟨x,hh x h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [← e,size]
    exact maximumOn_le_iff.mp (le_refl (maximumOn ⊤ (fun x : H => p x))) A
      (fun _ _ => Subgroup.mem_top _) ((embed_bad H p A).mp (by rwa [e]))
  · apply maximumOn_le_iff.mpr
    intro A _ hb
    rw [← size]
    refine maximumOn_le_iff.mp (le_refl (maximumOn H p)) (embed H A) ?_
      ((embed_bad H p A).mpr hb)
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property

abbrev Punctured (K : Type*) [Group K] := {x : K // x ≠ 1}
def fill {K : Type*} [Group K] (p : Punctured K → Bool) (x : K) :=
  if h : x ≠ 1 then p ⟨x,h⟩ else false
def onSubgroup (H : Subgroup G) (p : Punctured H → Bool) (x : G) :=
  if h : x ∈ H then fill p ⟨x,h⟩ else false

omit [Fintype G] in
lemma onSubgroup_val (H : Subgroup G) (p : Punctured H → Bool) (x : H) :
    onSubgroup H p x = fill p x := by simp [onSubgroup,x.property]

theorem actual_prescription {n : ℕ} {c : G → Bool} (h : Successful n c)
    (H : Subgroup G) (hs : Smooth H) (p : Punctured H → Bool)
    (sym : ∀ x : Punctured H, p ⟨x.val⁻¹,inv_ne_one.mpr x.property⟩ = p x) :
    maximum (patch H c (onSubgroup H p)) < max (3*n) (maximum (fill p)+n) := by
  have s : Symm (fill p) := by
    intro g
    by_cases he : g = 1
    · simp [he]
    · simpa [fill,he,inv_ne_one.mpr he] using sym ⟨g,he⟩
  have hp : ∀ g ∈ H, onSubgroup H p g⁻¹ = onSubgroup H p g := by
    intro g hg
    change onSubgroup H p (↑((⟨g,hg⟩ : H)⁻¹)) = onSubgroup H p (↑(⟨g,hg⟩ : H))
    rw [onSubgroup_val,onSubgroup_val]; exact s _
  have e := (h.2 H hs (onSubgroup H p) hp).2
  rw [maximumOn_eq,show (fun x : H => onSubgroup H p x) = fill p from funext (onSubgroup_val H p)] at e
  exact e

end PaperII.Power
