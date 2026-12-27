module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! R02-B01. A nonsingular integer matrix need not be a unit modulo D.
    The lift in the proof is canonical, so no quotient choice is needed. -/

namespace PaperII.Families
open Matrix Module Submodule
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ℕ}

theorem injInt (F : Matrix ι ι ℤ) (hF : F.det ≠ 0) :
    Function.Injective (Matrix.toLin' F) := by
  intro x y h
  change F *ᵥ x = F *ᵥ y at h
  have q := congrArg (fun v => F.adjugate *ᵥ v) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at q
  exact smul_right_injective (ι → ℤ) hF q

theorem indexInt (F : Matrix ι ι ℤ) (hF : F.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range (toLin' F)) = F.det.natAbs := by
  let f := toLin' F
  let e := LinearEquiv.ofInjective f (injInt F hF)
  rw [← LinearMap.det_toLin' F]
  exact (Submodule.natAbs_det_equiv f.range e).symm

def liftZ (x : ι → ZMod D) : ι → ℤ := fun i => (x i).cast

def reduceZ (D : ℕ) (x : ι → ℤ) : ι → ZMod D := fun i => (x i : ZMod D)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem reduceLift (x : ι → ZMod D) : reduceZ D (liftZ x) = x := by
  funext i
  exact ZMod.intCast_zmod_cast (x i)

def modMap (D : ℕ) (F : Matrix ι ι ℤ) :=
  toLin' (F.map (Int.castRingHom (ZMod D)))

theorem mapLift (F : Matrix ι ι ℤ) (x : ι → ZMod D) :
    reduceZ D (toLin' F (liftZ x)) = modMap D F x := by
  have h : (Int.castRingHom (ZMod D)) ∘ liftZ x = x := reduceLift x
  funext i
  exact ((Int.castRingHom (ZMod D)).map_mulVec F (liftZ x) i).trans
    (by rw [h]; rfl)

theorem existsDivision (F : Matrix ι ι ℤ) (x : LinearMap.ker (modMap D F)) :
    ∃ v : ι → ℤ, toLin' F (liftZ x.val) = (D : ℤ) • v := by
  have h : reduceZ D (toLin' F (liftZ x.val)) = 0 :=
    (mapLift F x.val).trans x.property
  have hd : ∀ i, (D : ℤ) ∣ (toLin' F (liftZ x.val)) i :=
    fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose v hv using hd
  exact ⟨v, funext hv⟩

theorem kernelBound (F : Matrix ι ι ℤ) (hF : F.det ≠ 0) (D : ℕ) :
    Nat.card (LinearMap.ker (modMap D F)) ≤ F.det.natAbs := by
  let V := LinearMap.range (toLin' F)
  have he : Nat.card ((ι → ℤ) ⧸ V) = F.det.natAbs := indexInt F hF
  have : Finite ((ι → ℤ) ⧸ V) :=
    Nat.finite_of_card_ne_zero (he ▸ Int.natAbs_ne_zero.mpr hF)
  choose v hv using (existsDivision (D := D) F)
  rw [← he]
  apply Nat.card_le_card_of_injective
    (fun x : LinearMap.ker (modMap D F) => (Submodule.Quotient.mk (v x) : (ι → ℤ) ⧸ V))
  intro x y h
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq V).mp h
  have hz' : liftZ x.val - liftZ y.val = (D : ℤ) • z := by
    apply injInt F hF
    rw [map_sub, map_smul, hv x, hv y, ← smul_sub, hz]
  apply Subtype.ext
  funext i
  have hc := congrArg (fun a : ℤ => (a : ZMod D)) (congrFun hz' i)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, liftZ, ZMod.intCast_zmod_cast] at hc
  exact sub_eq_zero.mp hc

theorem fiberBound (F : Matrix ι ι ℤ) (hF : F.det ≠ 0) (D : ℕ) [NeZero D]
    (b : ι → ZMod D) :
    Nat.card {x : ι → ZMod D // modMap D F x = b} ≤ F.det.natAbs := by
  by_cases h : ∃ y, modMap D F y = b
  · obtain ⟨y, hy⟩ := h
    let f : {x : ι → ZMod D // modMap D F x = b} → LinearMap.ker (modMap D F) :=
      fun x => ⟨x.val - y, by rw [LinearMap.mem_ker, map_sub, x.property, hy, sub_self]⟩
    refine le_trans (Nat.card_le_card_of_injective f ?_) (kernelBound F hF D)
    intro x z e
    exact Subtype.ext (sub_left_inj.mp (show x.val - y = z.val - y from congrArg Subtype.val e))
  · have : IsEmpty {x : ι → ZMod D // modMap D F x = b} :=
      ⟨fun x => h ⟨x.val, x.property⟩⟩
    simp

theorem mixedBound {ν : Type*} [Fintype ν] (F : Matrix ι ι ℤ) (hF : F.det ≠ 0)
    (d : ν → ℕ) [∀ i, NeZero (d i)] (b : ∀ i, ι → ZMod (d i)) :
    Nat.card (∀ i, {x : ι → ZMod (d i) // modMap (d i) F x = b i}) ≤
      F.det.natAbs ^ Fintype.card ν := by
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : ν, F.det.natAbs :=
      Finset.prod_le_prod (fun i _ => fiberBound F hF (d i) (b i))
    _ = _ := by simp

/-- The labels themselves need not be distinct. Each round has a parent and
    a child, and the child inherits the parent's bits off the new index. -/
theorem roundSpan {α : Type*} [Nonempty α] (z : α → ι → ℚ)
    (step : ∀ i : ι, ∃ p c : α, z p i = 0 ∧ z c i = 1 ∧
      ∀ k, k ≠ i → z c k = z p k) :
    affineSpan ℚ (Set.range z) = ⊤ := by
  have hne := (Set.range_nonempty z).mono (subset_affineSpan ℚ (Set.range z))
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp
  rw [direction_affineSpan]
  apply top_unique
  rw [← (Pi.basisFun ℚ ι).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, c, hp, hc, hk⟩ := step i
  have he : Pi.basisFun ℚ ι i = z c -ᵥ z p := by
    funext k
    by_cases h : k = i
    · subst k
      simp [Pi.basisFun_apply, hc, hp]
    · simp [Pi.basisFun_apply, h, hk k h]
  rw [he]
  exact vsub_mem_vectorSpan ℚ (Set.mem_range_self c) (Set.mem_range_self p)


theorem cyclicSource (n D : ℕ) [NeZero n] [NeZero D] :
    Nat.card (ZMod n →+ ZMod D) ≤ n := by
  let F : Matrix Unit Unit ℤ := fun _ _ => n
  have hdet : F.det = (n : ℤ) := by rw [Matrix.det_unique]
  have hn : F.det ≠ 0 := by rw [hdet]; exact_mod_cast (NeZero.ne n)
  let enc : (ZMod n →+ ZMod D) → LinearMap.ker (modMap D F) := fun f =>
    ⟨fun _ => f 1, by
      rw [LinearMap.mem_ker]
      funext i
      have h := (map_nsmul f n (1 : ZMod n)).symm
      simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero] at h
      simp [modMap, Matrix.mulVec, dotProduct]
      change (((n:ℤ) : ZMod D) * f 1) = 0
      simpa using h⟩
  have hi : Function.Injective enc := by
    intro f g e
    have eq1 : f 1 = g 1 := congrFun (congrArg Subtype.val e) ()
    apply AddMonoidHom.ext
    intro x
    have hx : x.val • (1 : ZMod n) = x := by simp [nsmul_eq_mul]
    rw [← hx, map_nsmul, map_nsmul, eq1]
  have h := (Nat.card_le_card_of_injective enc hi).trans (kernelBound F hn D)
  rw [hdet] at h
  simpa using h

local instance finiteHoms {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Finite U] [Finite V] :
    Finite (U →+ V) := Finite.of_injective (fun f : U →+ V => (f : U → V)) DFunLike.coe_injective

theorem finiteSource (H : Type*) [AddCommGroup H] [Finite H] (D : ℕ) [NeZero D] :
    Nat.card (H →+ ZMod D) ≤ Nat.card H := by
  classical
  obtain ⟨κ, _, n, hp, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  let u := e.trans (DirectSum.addEquivProd _)
  have hnn (i : κ) : NeZero (n i) := ⟨by have := hp i; omega⟩
  let v := Pi.addMonoidHomAddEquiv (fun i => ZMod (n i)) (ZMod D)
  let enc := fun f : H →+ ZMod D => v (f.comp u.symm.toAddMonoidHom)
  have hi : Function.Injective enc := by
    intro f g h
    have h' : f.comp u.symm.toAddMonoidHom = g.comp u.symm.toAddMonoidHom := v.injective h
    apply AddMonoidHom.ext
    intro x
    simpa using DFunLike.congr_fun h' (u x)
  apply le_trans (Nat.card_le_card_of_injective enc hi)
  rw [Nat.card_congr u.toEquiv, Nat.card_pi, Nat.card_pi]
  exact Finset.prod_le_prod fun i _ => by rw [Nat.card_zmod]; exact cyclicSource (n i) D

theorem homProduct (H : Type*) [AddCommGroup H] [Finite H] {ν : Type*} [Fintype ν]
    (d : ν → ℕ) [∀ i, NeZero (d i)] :
    Nat.card (H →+ ((i : ν) → ZMod (d i))) ≤ Nat.card H ^ Fintype.card ν := by
  let enc := fun (f : H →+ ((i : ν) → ZMod (d i))) i =>
    (Pi.evalAddMonoidHom (fun i => ZMod (d i)) i).comp f
  have hi : Function.Injective enc := by
    intro f g h
    apply AddMonoidHom.ext
    intro x
    funext i
    exact DFunLike.congr_fun (congrFun h i) x
  apply le_trans (Nat.card_le_card_of_injective enc hi)
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ _i : ν, Nat.card H :=
      Finset.prod_le_prod fun i _ => finiteSource H (d i)
    _ = _ := by simp


/-- Restrict to the listed elements, subtract one representative map for
    that restriction, and descend the difference to the finite quotient. -/
theorem presentationBound {U : Type*} [AddCommGroup U] {κ : Type*} [Fintype κ]
    (x : κ → U) (hf : Finite (U ⧸ AddSubgroup.closure (Set.range x)))
    {ν : Type*} [Fintype ν] (d : ν → ℕ) [∀ i, NeZero (d i)] :
    Nat.card (U →+ ((i : ν) → ZMod (d i))) ≤
      Nat.card ((i : ν) → ZMod (d i)) ^ Fintype.card κ *
      Nat.card (U ⧸ AddSubgroup.closure (Set.range x)) ^ Fintype.card ν := by
  classical
  let G := (i : ν) → ZMod (d i)
  let S := AddSubgroup.closure (Set.range x)
  let res := fun (f : U →+ G) i => f (x i)
  have hr : ∀ a : κ → G, ∃ f : U →+ G, a ∈ Set.range res → res f = a := by
    intro a
    by_cases h : a ∈ Set.range res
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun ha => (h ha).elim⟩
  choose base hb using hr
  have hv (f : U →+ G) : S ≤ (f - base (res f)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.sub_apply, sub_eq_zero]
    exact (congrFun (hb (res f) (Set.mem_range_self f)) i).symm
  let enc := fun f : U →+ G =>
    (res f, QuotientAddGroup.lift S (f - base (res f)) (hv f))
  have hi : Function.Injective enc := by
    intro f g h
    have h₁ : res f = res g := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply AddMonoidHom.ext
    intro a
    have q := DFunLike.congr_fun h₂ (a : U ⧸ S)
    change f a - base (res f) a = g a - base (res g) a at q
    rw [h₁] at q
    exact sub_left_inj.mp q
  apply le_trans (Nat.card_le_card_of_injective enc hi)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := κ)]
  exact Nat.mul_le_mul_left _ (homProduct (U ⧸ S) d)

end PaperII.Families
