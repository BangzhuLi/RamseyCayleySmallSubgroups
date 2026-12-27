module

public import PaperII.Families.Projective
public import PaperII.Families.Lower

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Matrix Multiplicative
variable {G F : Type} [Group G] [Field F] {a b : ℕ}

abbrev Idx (a b : ℕ) := Fin a ⊕ Fin b

def upperBlock (X : Matrix (Fin a) (Fin b) F) : Lin F (Idx a b) where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply,fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply,fromBlocks_one]

theorem upperBlock_det (X : Matrix (Fin a) (Fin b) F) :
    (upperBlock X).val.det = 1 := by
  simp [upperBlock,det_fromBlocks_zero₂₁]

def ContainsSL {D : Type} [Fintype D] [DecidableEq D] (B : Subgroup (Lin F D)) : Prop :=
  ∀ u : Lin F D, u.val.det = 1 → u ∈ B

def blockMap (B : Subgroup (Lin F (Idx a b))) (h : ContainsSL B) :
    Multiplicative (Matrix (Fin a) (Fin b) F) →* B where
  toFun x := ⟨upperBlock x.toAdd,h _ (upperBlock_det _)⟩
  map_one' := Subtype.ext (Units.ext fromBlocks_one)
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    change fromBlocks 1 (x.toAdd + y.toAdd) 0 1 =
      fromBlocks 1 x.toAdd 0 1 * fromBlocks 1 y.toAdd 0 1
    simp [fromBlocks_multiply,add_comm]

theorem block_inj (B : Subgroup (Lin F (Idx a b))) (h : ContainsSL B)
    (π : B →* G) (hs : ScalarKernel π) :
    Function.Injective (π.comp (blockMap B h)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨c,hc⟩ := hs (blockMap B h x) hx
  change fromBlocks 1 x.toAdd 0 1 = c • (1 : Matrix (Idx a b) (Idx a b) F) at hc
  change x = 1
  apply Multiplicative.toAdd.injective
  change x.toAdd = 0
  ext i j
  have he := congrArg (fun M : Matrix (Idx a b) (Idx a b) F => M (.inl i) (.inr j)) hc
  simpa [Matrix.one_apply] using he

omit [Field F] in
theorem matrix_card {D E : Type} [Finite D] [Finite E] [Finite F] :
    Nat.card (Matrix D E F) = Nat.card F ^ (Nat.card D * Nat.card E) := by
  rw [← Nat.card_congr Matrix.of, Nat.card_fun, Nat.card_fun, ← pow_mul, Nat.mul_comm]

theorem block_elementary [Finite F] (p f : ℕ) (hp : p.Prime) [CharP F p]
    (hq : Nat.card F = p^f)
    (B : Subgroup (Lin F (Idx a b))) (h : ContainsSL B)
    (π : B →* G) (hs : ScalarKernel π) :
    Elementary G p (f*(a*b)) := by
  let u := π.comp (blockMap B h)
  refine ⟨hp,u.range,?_,?_,?_⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective (block_inj B h π hs)).toEquiv]
    rw [Nat.card_congr (Multiplicative.ofAdd (α := Matrix (Fin a) (Fin b) F)).symm,
      matrix_card,Nat.card_fin,Nat.card_fin,hq,pow_mul p f]
  · intro x y
    obtain ⟨v,rfl⟩ := u.rangeRestrict_surjective x
    obtain ⟨w,rfl⟩ := u.rangeRestrict_surjective y
    rw [← map_mul,← map_mul,mul_comm v w]
  · intro x
    obtain ⟨v,rfl⟩ := u.rangeRestrict_surjective x
    rw [← map_pow]
    have hv : v^p = 1 := by
      apply Multiplicative.toAdd.injective
      change p • v.toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p,zero_smul]
    rw [hv,map_one]

theorem block_sizes [Finite G] [Finite F] (p f : ℕ) (hp : p.Prime) [CharP F p]
    (hq : Nat.card F = p^f)
    (B : Subgroup (Lin F (Idx a b))) (h : ContainsSL B)
    (π : B →* G) (onto : Function.Surjective π) (hs : ScalarKernel π) :
    p^(f*(a*b)) ≤ Nat.card G ∧ Nat.card G ≤ Nat.card (Lin F (Idx a b)) ∧
      Nat.card (Lin F (Idx a b)) ≤ p^(f*((a+b)^2)) := by
  obtain ⟨_,U,hu,_,_⟩ := block_elementary p f hp hq B h π hs
  refine ⟨hu.ge.trans U.card_le_card_group,
    (Nat.card_le_card_of_surjective π onto).trans B.card_le_card_group,?_⟩
  apply (Nat.card_le_card_of_injective (fun x : Lin F (Idx a b) => x.val)
    Units.val_injective).trans
  rw [matrix_card,hq,pow_mul p f, pow_two]
  simp [Idx]

theorem balanced_blocks (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) :
    (a+b)^2 ≤ 5*(a*b) := by
  nlinarith [Nat.mul_le_mul_left (b-a) (show b-a ≤ 1 by omega),
    Nat.mul_le_mul ha (ha.trans hab)]

end PaperII.Families
