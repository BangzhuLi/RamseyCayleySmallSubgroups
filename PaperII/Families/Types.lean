module

public import PaperII.Families.Linear

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup PaperII.IID

def TypeCover (A : Type) [Group A] (m bound : ℕ) : Prop :=
  ∃ T : Finset (Subgroup A), T.card ≤ bound ∧ (∀ H ∈ T, Nat.card H ≤ m) ∧
    ∀ K : Subgroup A, Nat.card K ≤ m → ∃ H ∈ T, Nonempty (H ≃* K)

def HomBound (A : Type) [Group A] (m cost : ℕ) : Prop :=
  ∀ H : Subgroup A, Nat.card H ≤ m → Nat.card (H →* A) ≤ cost

/-- The remaining small/large-index enumeration problem, for realizable types only. -/
def ChainCover : Prop :=
  ∀ c : ℕ, ∃ b N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : Type) [Group A] [Finite A],
    Nat.card A ≤ N^5 → HomBound A ((Nat.log 2 N)^3) (N^c) →
    TypeCover A ((Nat.log 2 N)^3) (N^b)

theorem types_to_actual (A : Type) [Group A] [Finite A] {m b c : ℕ}
    (cover : TypeCover A m b) (hom : HomBound A m c) :
    small A m ≤ b*c := by
  classical
  obtain ⟨T,hT,hs,h⟩ := cover
  let X := {K : Subgroup A // Nat.card K ≤ m}
  let R (H : T) := H.val →* A
  let _ : ∀ H : T, Finite (R H) := fun H =>
    Finite.of_injective (fun r : R H => (r : H.val → A)) DFunLike.coe_injective
  have rep (K : X) : ∃ H : T, ∃ f : R H, f.range = K.val := by
    obtain ⟨H,hH,⟨e⟩⟩ := h K.val K.property
    refine ⟨⟨H,hH⟩,K.val.subtype.comp e.toMonoidHom,?_⟩
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      exact ⟨y,congrArg (fun z : K.val => z.val) hy⟩
  choose t f hf using rep
  let code : X → Sigma R := fun K => ⟨t K,f K⟩
  let dec : Sigma R → Subgroup A := fun w => w.snd.range
  have hinj : Function.Injective code := fun K J e =>
    Subtype.ext ((hf K).symm.trans ((congrArg dec e).trans (hf J)))
  apply (Nat.card_le_card_of_injective code hinj).trans
  apply (sigma_bound (B := R) (fun H => hom _ (hs H.val H.property))).trans
  simpa using Nat.mul_le_mul_right c hT

theorem matrix_overhead {l d : ℕ} (hl : 1 ≤ l) (hd : d^2 ≤ 5*l) :
    (1+d*l^3)^d ≤ (2^l)^35 := by
  let t := Nat.log 2 l + 1
  have ht : t^2 ≤ 4*l := (square_step _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have he : d*t ≤ 5*l := by
    have hs : (d*t)^2 ≤ (5*l)^2 := by rw [mul_pow]; nlinarith [Nat.mul_le_mul hd ht]
    nlinarith
  have h1 : 1 ≤ l^4 := Nat.one_le_pow 4 l hl
  have h2 : d ≤ 5*l := by nlinarith
  have h3 : 1+d*l^3 ≤ 6*l^4 := by nlinarith [Nat.mul_le_mul_right (l^3) h2]
  have h4 : 6 ≤ 2^(3*t) := by
    exact (show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right 3 (Nat.succ_pos _)))
  have h5 : l ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide) l).le
  apply (Nat.pow_le_pow_left (h3.trans (Nat.mul_le_mul h4 (Nat.pow_le_pow_left h5 4))) d).trans
  rw [← pow_mul,← pow_add,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem linear_hom_bound (A : Type) [Field A] [Finite A] (D : Type) [Fintype D] [DecidableEq D]
    (p N k : ℕ) [Fact p.Prime] [CharP A p] (hN : 2 ≤ N)
    (hl : Fintype.card D ^ 2 ≤ 5 * Nat.log 2 N)
    (hA : Nat.card (Lin A D) ≤ N^5) (hk : Nat.log p ((Nat.log 2 N)^3) ≤ k) :
    HomBound (Lin A D) ((Nat.log 2 N)^3) (N^(5*(k+1)+35)) := by
  intro H hH
  apply (hom_cutoff H A D p (Nat.log 2 N) hH).trans
  rw [pow_add N (5*(k+1)),pow_mul N 5]
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_right Nat.card_pos (Nat.succ_le_succ hk)).trans
      (Nat.pow_le_pow_left hA _)
  · exact (matrix_overhead (log_est hN).1 hl).trans
      (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _)

theorem small_mono (A : Type) [Group A] [Finite A] {x y : ℕ} (h : x ≤ y) :
    small A x ≤ small A y :=
  subprob (fun (_ : Subgroup A) e => le_trans e h)

theorem linear_count (chain : ChainCover) (k : ℕ) :
    ∃ b N₀ : ℕ, ∀ (G : Type) [Group G] [Finite G] (p : ℕ), Four G p →
      N₀ ≤ Nat.card G → Nat.log p ((Nat.log 2 (Nat.card G))^3) ≤ k →
      IID.small G ≤ Nat.card G ^ b := by
  let c := 5*(k+1)+35
  obtain ⟨b,N₀,hc⟩ := chain c
  refine ⟨b+c+1,max N₀ 32,?_⟩
  intro G _ _ p h hn hk
  obtain ⟨F,fi,ff,fc,f,a,b',hf,hq,ha,hab,hb,B,π,onto,hB,hπ⟩ := presentation h
  let N := Nat.card G
  let l := Nat.log 2 N
  let d := a+b'
  let A := Lin F (Idx a b')
  let r := f*(a*b')
  let _ : Fact p.Prime := ⟨h.1⟩
  obtain ⟨h0,h32⟩ := max_le_iff.mp hn
  have hl : 5 ≤ l := Nat.le_log_of_pow_le (by decide) h32
  obtain ⟨hu,_,hv⟩ := block_sizes p f h.1 hq B hB π onto hπ
  have hr : r ≤ l := Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left h.1.two_le r).trans hu)
  have hd : d^2 ≤ 5*l := (balanced_blocks ha hab hb).trans
    (Nat.mul_le_mul_left 5 ((Nat.le_mul_of_pos_left _ hf).trans hr))
  have hd' : d ≤ l^2 := by nlinarith
  have hdD : Fintype.card (Idx a b') = d := by simp [d,Idx]
  have hA : Nat.card A ≤ N^5 := by
    apply hv.trans
    apply le_trans _ (Nat.pow_le_pow_left hu 5)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right h.1.pos
    calc
      _ ≤ f*(5*(a*b')) := Nat.mul_le_mul_left _ (balanced_blocks ha hab hb)
      _ = _ := by ring
  have hom := linear_hom_bound F (Idx a b') p N k (by dsimp [N]; omega)
    (by rw [hdD]; exact hd) hA hk
  have ht := types_to_actual A (hc N h0 A hA hom) hom
  apply (projective_count B π onto hπ (by rw [hdD]; dsimp [d]; omega) l).trans
  rw [pow_succ, pow_add,hdD]
  apply Nat.mul_le_mul_right
  exact (small_mono A (show l*d ≤ l^3 by nlinarith [Nat.mul_le_mul_left l hd'])).trans ht

theorem linear_upper (iid : IndependentBits) (chain : ChainCover)
    (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] (p : ℕ → ℕ)
    (four : ∀ i, Four (G i) (p i)) (grow : Grows G) (h : PositiveLiminf G p) :
    RealWhp G := by
  obtain ⟨δ,hd,j,hj⟩ := (liminf_iff G p).mp h
  obtain ⟨b,N₀,hb⟩ := linear_count chain ⌈3/δ⌉₊
  obtain ⟨s,hs⟩ := grow (max 4 N₀)
  apply (whp_iff_real G grow).mp
  refine whp_of_count iid G grow ⟨b,max s j,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := max_le_iff.mp hi
  obtain ⟨h4,hN⟩ := max_le_iff.mp (hs i h1)
  exact hb _ _ (four i) hN (sylow_cutoff h4 (four i).1 hd (hj i h2))

theorem linear_iff_of_bits_box_chain (iid : IndependentBits) (box : UniformBox)
    (chain : ChainCover) (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p :=
  ⟨linear_lower box G p four grow,linear_upper iid chain G p four grow⟩

end PaperII.Families
