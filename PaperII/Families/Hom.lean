module

public import PaperII.Families.Rep
public import PaperII.Families.Count

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup

theorem fiber_bound {X Y : Type*} [Finite X] [Finite Y] (f : X → Y)
    {m : ℕ} (h : ∀ y, Nat.card {x // f x = y} ≤ m) :
    Nat.card X ≤ Nat.card Y * m := by
  let B (y : Y) := {x // f x = y}
  let code : X → Sigma B := fun x => ⟨f x,x,rfl⟩
  exact (Nat.card_le_card_of_injective code (fun _ _ e =>
    congrArg (fun z : Sigma B => z.snd.val) e)).trans (sigma_bound h)

theorem hom_rank (H A : Type*) [Group H] [Finite H] [Group A] [Finite A] :
    Nat.card (H →* A) ≤ Nat.card A ^ Group.rank H := by
  obtain ⟨S,hS,hg⟩ := Group.rank_spec H
  let f : (H →* A) → (S → A) := fun r x => r x.val
  have hi : Function.Injective f := fun _ _ h =>
    MonoidHom.eq_of_eqOn_dense hg (fun x hx => congrFun h ⟨x,hx⟩)
  simpa [Nat.card_fun,hS] using Nat.card_le_card_of_injective f hi

theorem p_rank {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (hp : IsPGroup p H) : p ^ Group.rank H ≤ Nat.card H := by
  classical
  have grow (n : ℕ) (hn : n ≤ Group.rank H) :
      ∃ S : Finset H, S.card ≤ n ∧ p ^ n ≤ Nat.card (closure (S : Set H)) := by
    induction n with
    | zero => exact ⟨∅,le_rfl,by rw [pow_zero]; exact Nat.card_pos⟩
    | succ n ih =>
      obtain ⟨S,hS,hk⟩ := ih (by omega)
      obtain ⟨x,hx⟩ : ∃ x, x ∉ closure (S : Set H) := by
        by_contra! hall
        have h : closure (S : Set H) = ⊤ := top_unique (fun x _ => hall x)
        exact (show S.card < Group.rank H by omega).not_ge (Group.rank_le h)
      let T := insert x S
      have lt : closure (S : Set H) < closure (T : Set H) := by
        refine lt_of_le_not_ge (closure_mono (Finset.subset_insert x S)) ?_
        exact fun h => hx (h (subset_closure (Finset.mem_insert_self x S)))
      obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (closure (S : Set H)))
      obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp (hp.to_subgroup (closure (T : Set H)))
      have hs := card_lt_of_lt lt
      rw [hi,hj] at hs
      have hp1 := (Fact.out : Nat.Prime p).one_lt
      refine ⟨T,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),?_⟩
      rw [hi] at hk
      rw [hj]
      exact (Nat.pow_le_pow_iff_right hp1).mpr (Nat.succ_le_of_lt
        (((Nat.pow_le_pow_iff_right hp1).mp hk).trans_lt ((Nat.pow_lt_pow_iff_right hp1).mp hs)))
  obtain ⟨S,_,h⟩ := grow (Group.rank H) le_rfl
  exact h.trans (card_le_card_group _)

variable {H F D I : Type*} [Group H] [Field F] [Fintype D] [DecidableEq D]

def orbit (r : Act H F D) := Set.range (fun u : (Matrix D D F)ˣ =>
  fun g : H => u⁻¹ * r g * u)

theorem orbit_eq (r s : Act H F D) (u : (Matrix D D F)ˣ)
    (h : intertwines r s u.val) : orbit r = orbit s := by
  have hu (g : H) : r g * u = u * s g := Units.ext (h g)
  unfold orbit
  rw [← (Equiv.mulLeft u).surjective.range_comp]
  congr 1
  funext v g
  change (u*v)⁻¹ * r g * (u*v) = v⁻¹ * s g * v
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (r g), hu]
  simp [mul_assoc]

theorem fixed_family [Finite H] [Finite F] [Finite I] (P : Subgroup H)
    (r : I → Act H F D) (inj : Function.Injective r) (hn : (P.index : F) ≠ 0)
    (agree : ∀ i j, ∀ x ∈ P, r i x = r j x) :
    Nat.card I ≤ (P.index * Fintype.card D) ^ Fintype.card D * Nat.card (Matrix D D F)ˣ := by
  classical
  let C := Set.range (fun i => orbit (r i))
  let a : I → C := Set.rangeFactorization _
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp
    (show Function.Surjective a from Set.rangeFactorization_surjective)
  have ha (c : C) : orbit (r (s c)) = c.val := congrArg Subtype.val (hs c)
  have sep (c d : C) (h : c ≠ d) (u : (Matrix D D F)ˣ) :
      ¬ intertwines (r (s c)) (r (s d)) u.val := by
    intro e
    exact h (Subtype.ext ((ha c).symm.trans ((orbit_eq _ _ u e).trans (ha d))))
  have code (i : I) : ∃ u : (Matrix D D F)ˣ,
      (fun g => u⁻¹ * r (s (a i)) g * u) = fun g => r i g := by
    change (fun g => r i g) ∈ orbit (r (s (a i)))
    rw [ha]
    change (fun g => r i g) ∈ orbit (r i)
    exact ⟨1,by simp⟩
  choose u hu using code
  let f (i : I) := (a i,u i)
  have hf : Function.Injective f := by
    intro i j h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    apply inj
    have hh := hu i
    rw [h1,h2,hu j] at hh
    exact MonoidHom.ext (congrFun hh.symm)
  apply (Nat.card_le_card_of_injective f hf).trans
  rw [Nat.card_prod]
  apply Nat.mul_le_mul_right
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite (H ⧸ P)
  rw [index_eq_card, Nat.card_eq_fintype_card] at hn
  rw [index_eq_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact fixed_restriction P (fun c => r (s c)) hn (fun _ _ => agree _ _) sep

theorem hom_sylow (H F D : Type*) [Group H] [Finite H] [Field F] [Finite F]
    [Fintype D] [DecidableEq D] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Nat.card (Act H F D) ≤
      Nat.card (Matrix D D F)ˣ ^ (Nat.log p (Nat.card H) + 1) *
        (Nat.card H * Fintype.card D) ^ Fintype.card D := by
  classical
  let P : Sylow p H := Classical.arbitrary _
  let Q : Subgroup H := P
  have hn : (Q.index : F) ≠ 0 :=
    fun e => P.not_dvd_index ((CharP.cast_eq_zero_iff F p Q.index).mp e)
  have hr : Group.rank Q ≤ Nat.log p (Nat.card H) :=
    Nat.le_log_of_pow_le (Fact.out : Nat.Prime p).one_lt
      ((p_rank P.isPGroup).trans Q.card_le_card_group)
  have hi : Q.index ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos Q.index_dvd_card
  let A := (Matrix D D F)ˣ
  let _ : Finite (Act H F D) :=
    Finite.of_injective (fun r : Act H F D => (r : H → A)) DFunLike.coe_injective
  let _ : Finite (Act Q F D) :=
    Finite.of_injective (fun r : Act Q F D => (r : Q → A)) DFunLike.coe_injective
  let f : Act H F D → Act Q F D := fun r => r.comp Q.subtype
  have hf (w : Act Q F D) : Nat.card {r // f r = w} ≤
      (Q.index * Fintype.card D) ^ Fintype.card D * Nat.card A := by
    apply fixed_family Q Subtype.val Subtype.val_injective hn
    intro i j x hx
    exact DFunLike.congr_fun (i.property.trans j.property.symm) (⟨x,hx⟩ : Q)
  apply (fiber_bound f hf).trans
  have h1 := (hom_rank Q A).trans (Nat.pow_le_pow_right (Nat.card_pos (α := A)) hr)
  apply (Nat.mul_le_mul h1 (Nat.mul_le_mul_right (Nat.card A)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right (Fintype.card D) hi) (Fintype.card D)))).trans
  rw [pow_succ]
  exact le_of_eq (by ac_rfl)

theorem hom_cutoff (H F D : Type*) [Group H] [Finite H] [Field F] [Finite F]
    [Fintype D] [DecidableEq D] (p l : ℕ) [Fact p.Prime] [CharP F p]
    (hh : Nat.card H ≤ l^3) :
    Nat.card (Act H F D) ≤
      Nat.card (Matrix D D F)ˣ ^ (Nat.log p (l^3) + 1) *
        (1 + Fintype.card D * l^3) ^ Fintype.card D := by
  apply (hom_sylow H F D p).trans
  refine Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos
    (Nat.succ_le_succ (Nat.log_mono_right hh))) (Nat.pow_le_pow_left ?_ _)
  rw [Nat.mul_comm (Nat.card H)]
  exact (Nat.mul_le_mul_left _ hh).trans (Nat.le_add_left _ _)

end PaperII.Families
