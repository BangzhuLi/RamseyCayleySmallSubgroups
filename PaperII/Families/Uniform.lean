module

public import PaperII.Families.Orbits
public import PaperII.Families.Enumeration

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset PaperII.IID Multiplicative Additive

theorem equiv_of_eq_card {p : ℕ} [Fact p.Prime] (V W : Type)
    [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    [Module (ZMod p) V] [Module (ZMod p) W]
    (h : Nat.card V = Nat.card W) : Nonempty (V ≃+ W) := by
  have e : Module.finrank (ZMod p) V = Module.finrank (ZMod p) W :=
    Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
      ((space_size V (p := p)).symm.trans (h.trans (space_size W)))
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod p) V W e).toAddEquiv⟩

theorem realise_abelian {p k s : ℕ} [Fact p.Prime]
    (V W : Type) [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    [Module (ZMod p) V] [Module (ZMod p) W] (hv : Nat.card V = p^k) (hw : Nat.card W = p^s)
    (H : Type) [CommGroup H] [Finite H] (hH : Nat.card H = p^(k+s)) (he : ∀ x : H, x^p = 1) :
    ∃ u : Multiplicative V × Multiplicative W →* H, Function.Injective u := by
  let hmod : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule
    (fun x => Additive.toMul.injective ((toMul_nsmul p x).trans (he x.toMul)))
  have hc : Nat.card (V × W) = Nat.card (Additive H) := by
    rw [Nat.card_prod,hv,hw,← pow_add,Nat.card_congr (Additive.toMul (α := H)),hH]
  obtain ⟨E⟩ := equiv_of_eq_card (p := p) (V × W) (Additive H) hc
  let u : Multiplicative V × Multiplicative W →* H :=
    { toFun := fun z => toMul (E (z.1.toAdd,z.2.toAdd))
      map_one' := by
        change toMul (E 0) = 1
        rw [map_zero]; rfl
      map_mul' := by
        intro x y
        change toMul (E ((x.1.toAdd,x.2.toAdd)+(y.1.toAdd,y.2.toAdd))) = _
        rw [map_add]
        rfl }
  refine ⟨u,?_⟩
  intro x y h
  have e : (x.1.toAdd,x.2.toAdd) = (y.1.toAdd,y.2.toAdd) :=
    E.injective (Additive.toMul.injective h)
  exact Prod.ext (Multiplicative.toAdd.injective (Prod.mk.inj e).1)
    (Multiplicative.toAdd.injective (Prod.mk.inj e).2)

theorem realise_product {p k s : ℕ} [Fact p.Prime]
    (V W : Type) [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W]
    [Module (ZMod p) V] [Module (ZMod p) W] (hv : Nat.card V = p^k) (hw : Nat.card W = p^s)
    (G : Type) [Group G] [Finite G] (h : Elementary G p (k+s)) :
    ∃ u : Multiplicative V × Multiplicative W →* G, Function.Injective u := by
  obtain ⟨hp,H,hH,hc,he⟩ := h
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  obtain ⟨u,hu⟩ := realise_abelian V W hv hw H hH he
  exact ⟨H.subtype.comp u,H.subtype_injective.comp hu⟩

theorem uniform_box : UniformBox := by
  classical
  refine ⟨2^64,?_⟩
  intro G _ _ p r hr h
  have hp := h.1
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h0,h1,h2⟩ := slice_params p r hp hr
  let M := targetM r
  let n := Nat.clog p M - 1
  let s := r - (n+1)
  have hk : n+1 = Nat.clog p M := Nat.sub_add_cancel h1
  have hs : (n+1)+s = r := by dsimp [s,M] at *; omega
  have lo : p^n < M := Nat.pow_lt_of_lt_clog (by omega)
  have hi : M ≤ p^(n+1) := by rw [hk]; exact Nat.le_pow_clog hp.one_lt _
  let t := M / p^n
  obtain ⟨_,ht,hlo,hhi,_⟩ := box_size hp.two_le lo hi
  let U := Fin n → ZMod p
  let V := U × ZMod p
  let W := Fin s → ZMod p
  have hU : Fintype.card U = p^n := by simp [U,ZMod.card]
  have hv : Nat.card V = p^(n+1) := by
    rw [Nat.card_prod,Nat.card_zmod,Nat.card_eq_fintype_card,hU,pow_succ]
  have hw : Nat.card W = p^s := by rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  obtain ⟨u,hu⟩ := realise_product V W hv hw G (hs.symm ▸ h)
  let A := box U p t
  let B := A.image ofAdd
  let D := (differences A).image ofAdd
  have sub : ∀ x ∈ B, ∀ y ∈ B, x⁻¹*y ∈ D := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨w-v,mem_image.mpr ⟨(w,v),mem_product.mpr ⟨hw,hv⟩,rfl⟩,?_⟩
    rw [sub_eq_add_neg,add_comm,ofAdd_add,ofAdd_neg]
  obtain ⟨hA,hd⟩ := box_differences U ht
  rw [hU] at hA
  have hb : r*Nat.log 2 r/80 ≤ B.card := by
    rw [show B = A.image ofAdd from rfl,card_image_of_injective _ ofAdd.injective]
    change A.card = p^n*t at hA
    rw [hA]
    dsimp [t,M,targetM] at *
    omega
  have dd : D.card ≤ 2*targetM r :=
    card_image_le.trans (hd.trans (Nat.mul_le_mul_left 2 (hA.le.trans hhi)))
  exact graph_probability ((Nat.card_congr (Multiplicative.toAdd (α := V))).trans hv)
    ((Nat.card_congr (Multiplicative.toAdd (α := W))).trans hw)
    (hom_size V W hv hw) hr hk hs u hu B D sub hb dd

theorem abelian_necessary (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) (whp : RealWhp G) : RankBound G :=
  abelian_lower uniform_box G grow whp

theorem linear_necessary (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) (whp : RealWhp G) :
    PositiveLiminf G p :=
  linear_lower uniform_box G p four grow whp

theorem abelian_iff_of_independent_bits (iid : IndependentBits)
    (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : RealWhp G ↔ RankBound G :=
  abelian_iff_of_bits_box iid uniform_box G grow

theorem linear_iff_of_independent_bits (iid : IndependentBits)
    (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p :=
  linear_iff_of_bits_box iid uniform_box G p four grow

end PaperII.Families
