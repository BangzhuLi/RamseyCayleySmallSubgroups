module

public import PaperII.Families.Hom
public import PaperII.Families.Slices
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup
variable {p k s a : ℕ} [Fact p.Prime]
variable {X Y : Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]

theorem space_size (V : Type) [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  rw [Nat.card_congr (Module.finBasis (ZMod p) V).equivFun.toEquiv,
    Nat.card_fun,Nat.card_fin,Nat.card_zmod]

theorem hom_size (V W : Type) [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    [Module (ZMod p) V] [Module (ZMod p) W]
    (hv : Nat.card V = p^k) (hw : Nat.card W = p^s) :
    Nat.card (Multiplicative V →* Multiplicative W) = p^(s*k) := by
  have he : Module.finrank (ZMod p) V = k := Nat.pow_right_injective
    (Fact.out : Nat.Prime p).one_lt ((space_size (p := p) V).symm.trans hv)
  let e : (Fin k → W) ≃ (V →ₗ[ZMod p] W) :=
    ((Module.finBasisOfFinrankEq (ZMod p) V he).constr (ZMod p)).toEquiv
  rw [← Nat.card_congr AddMonoidHom.toMultiplicative,
    Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv,
    ← Nat.card_congr e,Nat.card_fun,Nat.card_fin,hw,pow_mul]

theorem kernel_count (hx : Nat.card X = p^k) (hy : Nat.card Y = p^s) (f : X →* Y)
    (ha : a ≤ k) :
    Nat.card {g : X →* Y // Nat.card (f/g).ker = p^a} ≤ p^(k*a+s*(k-a)) := by
  classical
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hX : IsPGroup p X := IsPGroup.iff_card.mpr ⟨k,hx⟩
  have hr := (Nat.pow_le_pow_iff_right hp).mp ((p_rank hX).trans_eq hx)
  let T := {H : Subgroup X // Nat.card H = p^a}
  let R (H : T) := (X ⧸ H.val) →* Y
  let _ : ∀ H : T, Finite (R H) := fun H => Finite.of_injective
    (fun r : R H => (r : (X ⧸ H.val) → Y)) DFunLike.coe_injective
  have bound (H : T) : Nat.card (R H) ≤ p^(s*(k-a)) := by
    have hc : Nat.card (X ⧸ H.val) = p^(k-a) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < p^a by positivity)
      rw [← pow_add,Nat.sub_add_cancel ha,← hx]
      have e := card_eq_card_quotient_mul_card_subgroup H.val
      rw [H.property] at e
      exact e.symm
    have hq := (Nat.pow_le_pow_iff_right hp).mp
      ((p_rank (hX.to_quotient H.val)).trans_eq hc)
    apply (hom_rank _ _).trans
    rw [hy,pow_mul]
    exact Nat.pow_le_pow_right (by positivity) hq
  let S := {g : X →* Y // Nat.card (f/g).ker = p^a}
  let code : S → Sigma R := fun g =>
    ⟨⟨(f/g.val).ker,g.property⟩,QuotientGroup.lift _ (f/g.val) le_rfl⟩
  let dec : Sigma R → (X →* Y) := fun z => z.snd.comp (QuotientGroup.mk' z.fst.val)
  have hi : Function.Injective code := by
    intro g u e
    have eq : f/g.val = f/u.val := congrArg dec e
    exact Subtype.ext (div_right_injective eq)
  apply (Nat.card_le_card_of_injective code hi).trans
  apply (sigma_bound bound).trans
  rw [pow_add,Nat.mul_comm k a,pow_mul p a]
  exact Nat.mul_le_mul_right _ ((exact_count _ (by positivity) X).trans
    (Nat.pow_le_pow_right (by positivity) hr))

end PaperII.Families
