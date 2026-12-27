module

public import PaperII.Families.Hom
public import Mathlib.RingTheory.IntegralDomain

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Matrix Subgroup
variable {G F D : Type} [Group G] [Field F] [Fintype D] [DecidableEq D]

abbrev Lin (F D : Type) [Field F] [Fintype D] [DecidableEq D] := (Matrix D D F)ˣ

def determinant (B : Subgroup (Lin F D)) : B →* Fˣ :=
  (Units.map Matrix.detMonoidHom).comp B.subtype

def ScalarKernel {B : Subgroup (Lin F D)} (π : B →* G) : Prop :=
  ∀ x ∈ π.ker, ∃ c : F, x.val.val = c • (1 : Matrix D D F)

theorem scalar_cost (B : Subgroup (Lin F D)) (π : B →* G) (hs : ScalarKernel π)
    (hd : 0 < Fintype.card D) :
    Nat.card (π.ker ⊓ (determinant B).ker : Subgroup B) ≤ Fintype.card D := by
  classical
  let K : Subgroup B := π.ker ⊓ (determinant B).ker
  choose c hc using fun x : K => hs x.val x.property.1
  let S := Polynomial.nthRootsFinset (Fintype.card D) (1 : F)
  have mem (x : K) : c x ∈ S := by
    apply (Polynomial.mem_nthRootsFinset hd 1).mpr
    have he : determinant B x.val = 1 := x.property.2
    have ht := congrArg Units.val he
    change (x.val.val.val).det = 1 at ht
    rwa [hc x,det_smul,det_one,mul_one] at ht
  let f : K → S := fun x => ⟨c x,mem x⟩
  have hi : Function.Injective f := by
    intro x y h
    have he : c x = c y := congrArg (fun t : S => t.val) h
    exact Subtype.ext (Subtype.ext (Units.ext (by rw [hc x,hc y,he])))
  apply (Nat.card_le_card_of_injective f hi).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  dsimp [S]
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem cyclic_split {B A : Type} [Group B] [Group A] [Finite A] [IsCyclic A]
    (χ : B →* A) (K : Subgroup B) :
    ∃ y ∈ K, K = (K ⊓ χ.ker) ⊔ zpowers y := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := K.map χ)
  obtain ⟨y,hy,he⟩ := z.property
  refine ⟨y,hy,le_antisymm ?_ (sup_le inf_le_left (zpowers_le.mpr hy))⟩
  intro x hx
  obtain ⟨m,hm⟩ := mem_zpowers_iff.mp (hz ⟨χ x,mem_map.mpr ⟨x,hx,rfl⟩⟩)
  have hc : (χ y)^m = χ x := by
    rw [he]
    exact congrArg (fun u : K.map χ => u.val) hm
  have ht : x / y^m ∈ K ⊓ χ.ker :=
    ⟨K.div_mem hx (K.zpow_mem hy _), MonoidHom.mem_ker.mpr
      (by rw [map_div,map_zpow,hc,div_self'])⟩
  have h1 : x / y^m ∈ (K ⊓ χ.ker) ⊔ zpowers y := (show K ⊓ χ.ker ≤ _ from le_sup_left) ht
  have h2 : y^m ∈ (K ⊓ χ.ker) ⊔ zpowers y :=
    (show zpowers y ≤ _ from le_sup_right) (mem_zpowers_iff.mpr ⟨m,rfl⟩)
  simpa only [div_mul_cancel] using ((K ⊓ χ.ker) ⊔ zpowers y).mul_mem h1 h2

theorem projective_count [Finite F] [Finite G] (B : Subgroup (Lin F D))
    (π : B →* G) (onto : Function.Surjective π) (hs : ScalarKernel π)
    (hd : 0 < Fintype.card D) (l : ℕ) :
    small G l ≤ small (Lin F D) (l * Fintype.card D) * Nat.card G := by
  classical
  let T := {H : Subgroup G // Nat.card H ≤ l}
  let K (H : T) := H.val.comap π
  let J (H : T) := K H ⊓ (determinant B).ker
  have bnd (H : T) : Nat.card ((J H).map B.subtype) ≤ l * Fintype.card D := by
    rw [card_map_of_injective B.subtype_injective]
    have hc := relIndex_mul_card π.ker (J H)
    rw [relIndex_ker] at hc
    rw [← hc]
    exact Nat.mul_le_mul
      ((card_le_of_le (map_le_iff_le_comap.mpr (show J H ≤ H.val.comap π from inf_le_left))).trans
        H.property)
      ((card_le_of_le (inf_le_inf_left _ (show J H ≤ (determinant B).ker from inf_le_right))).trans
        (scalar_cost B π hs hd))
  choose y _hy he using fun H : T => cyclic_split (determinant B) (K H)
  have dec (H : T) : H.val = (J H).map π ⊔ zpowers (π (y H)) := by
    calc
      H.val = (K H).map π := (map_comap_eq_self_of_surjective onto _).symm
      _ = _ := by
        conv => lhs; rw [he H,Subgroup.map_sup]
        change (J H).map π ⊔ (zpowers (y H)).map π = _
        congr 1
        ext z
        simp only [mem_map,mem_zpowers_iff]
        constructor
        · rintro ⟨w,⟨m,rfl⟩,rfl⟩
          exact ⟨m,(map_zpow π _ _).symm⟩
        · rintro ⟨m,rfl⟩
          exact ⟨_,⟨m,rfl⟩,map_zpow π _ _⟩
  let S := {H : Subgroup (Lin F D) // Nat.card H ≤ l * Fintype.card D}
  let code : T → S × G := fun H => (⟨(J H).map B.subtype,bnd H⟩,π (y H))
  have hi : Function.Injective code := by
    intro X Y e
    have h1 : J X = J Y := map_injective B.subtype_injective (congrArg (fun z : S × G => z.1.val) e)
    have h2 : π (y X) = π (y Y) := congrArg Prod.snd e
    exact Subtype.ext ((dec X).trans (by rw [h1,h2,← dec Y]))
  exact (Nat.card_le_card_of_injective code hi).trans_eq (Nat.card_prod _ _)

end PaperII.Families
