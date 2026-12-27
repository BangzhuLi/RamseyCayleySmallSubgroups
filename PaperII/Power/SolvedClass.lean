module

public import PaperII.Power.Joined

@[expose] public section

/-! One uniform choice for solvable groups and for orders with at most two
distinct prime divisors outside 2 and 3. This uses the
local construction from R02 B01, and specialises the coding and initial
segment arguments from R01 B01, without a simple-group input. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power.CoveredCase
universe v

def Covered (G : Type v) [Group G] : Prop :=
  Group.IsSolvable G ∨ Tower.Few (Nat.card G)

theorem local_at {G : Type v} [Group G] [Fintype G] (hc : Covered G)
    (I : Subgroup G) : Tower.At I := by
  rcases hc with h | h
  · let _ : Group.IsSolvable G := h
    exact Tower.solvableTower I
  · exact Tower.fewTower I (Tower.fewDvd I.card_subgroup_dvd_card h)

theorem encode {G : Type v} [Group G] [Fintype G] (hc : Covered G)
    {j k : ℕ} (hj : 0 < j) (hg : 2 ≤ Fintype.card G) (I : Subgroup G)
    (rel : Relevant I (densityLoss j) k) :
    ∃ r : Record G k (unitCost*j), decode r = I := by
  obtain ⟨size,X,hn,hx,hs⟩ := rel
  obtain ⟨P,Q,J,F,A,r,f,hp,hq,ji,cp,af,fj,ab,weight,eq⟩ := local_at hc I
  have aj := af.1.trans fj.1
  have sub : elems A ⊆ elems I := fun _ h => elem_iff.mpr (ji (aj (elem_iff.mp h)))
  have ch : cross (elems A) X ⊆ cross (elems I) X :=
    Finset.image_mono _ (Finset.product_subset_product sub Finset.Subset.rfl)
  have bound := abelian_cap hn hx ab (Nat.Coprime.of_dvd_left (Subgroup.card_dvd_of_le aj) cp)
    ((Finset.card_le_card ch).trans hs)
  have lt := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (weight.trans (tower_size hj bound af fj))
  obtain ⟨g,eg⟩ := grow_pad f lt
  have pi : P ≤ I := by rw [eq]; exact le_sup_left.trans le_sup_left
  have qi : Q ≤ I := by rw [eq]; exact le_sup_right.trans le_sup_left
  obtain ⟨B,h,eh⟩ := prime_code Nat.prime_two hg hp
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le pi)).trans size)
  obtain ⟨C,l,el⟩ := prime_code Nat.prime_three hg hq
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le qi)).trans size)
  refine ⟨(B,C,h,l,g),?_⟩
  change grow B.val _ h ⊔ grow C.val _ l ⊔ grow ⊥ _ g = I
  rw [eh,el,eg,← eq]

theorem cheap {G : Type v} [Group G] [Fintype G] (hc : Covered G)
    (hg : 2 ≤ Fintype.card G) (j : ℕ) (hj : 0 < j) : Cheap G unitCost j := by
  intro k
  let A := {I : Subgroup G // Relevant I (densityLoss j) k}
  have ex (I : A) := encode hc hj hg I.val I.property
  choose f hf using ex
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Nat.card_le_card_of_injective f inj).trans
  simp only [recordCount,Record,Nat.card_prod,Nat.card_fun,Nat.card_fin,s]
  rw [Nat.card_eq_fintype_card (α := G),two_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

def Simultaneous : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], Covered G → 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → ∀ M : Matching G,
      let n := ⌈C * scale G⌉₊
      ((failSet M n).card : ℝ) / Fintype.card (Bits M) ≤ error u n

def Bound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type v) [Group G] [Fintype G], Covered G → 2 ≤ Fintype.card G →
    ∃ c : G → Bool, Symm c ∧ (maximum c : ℝ) ≤ K * scale G

theorem simultaneous_prescriptions : Simultaneous.{v} := by
  obtain ⟨C₀,hC,u,hu,h⟩ := descriptions_unit.{v}
  refine ⟨C₀,hC,u,hu,?_⟩
  intro C hc
  obtain ⟨N,hN⟩ := h C hc
  refine ⟨N,?_⟩
  intro G _ _ cov hg hs M
  obtain ⟨_,_,x,y,t,B,⟨A⟩⟩ := hN G hg hs
  obtain ⟨F⟩ := assemble (cheap cov hg) x y t B A
  exact from_catalogue M (x.trans_le y) hu (toCatalogue F)

theorem two_primes : Bound.{v} := by
  have a := simultaneous_prescriptions.{v}
  obtain ⟨C₀,hC,u,hu,h⟩ := a
  let C := C₀ + (u:ℝ) + 128
  have uc : 0 ≤ (u:ℝ) := by positivity
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨N,hN⟩ := h C (by unfold C; linarith)
  let K : ℝ := (N:ℝ) + 2*(C+1)
  have nk : (N:ℝ) ≤ K := by unfold K; linarith
  have ck : 2*(C+1) ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) N]
  have kp : 0 < K := by linarith
  refine ⟨K,kp,?_⟩
  intro G _ _ cov hg
  have sc := one_le_scale hg
  by_cases hn : N ≤ Fintype.card G
  · let n := ⌈C * scale G⌉₊
    have cn : C ≤ (n : ℝ) := (le_mul_of_one_le_right cp.le sc).trans (Nat.le_ceil _)
    have un : u ≤ n := by exact_mod_cast (show (u:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    have ln : 128 ≤ n := by exact_mod_cast (show (128:ℝ) ≤ (n:ℝ) by unfold C at cn; linarith)
    obtain ⟨M⟩ := matching_exists G
    have strict : ((failSet M n).card : ℝ) / Fintype.card (Bits M) < 1 :=
      (hN G cov hg hn M).trans_lt (error_lt_one ln hu un)
    have good : ∃ w : Bits M, Successful n (colour M w) := by
      by_contra! he
      have e : failSet M n = univ := by ext w; simp [failSet,he w]
      rw [e,card_univ,div_self (by exact_mod_cast (Fintype.card_pos (α := Bits M)).ne')] at strict
      exact lt_irrefl _ strict
    obtain ⟨w,hw⟩ := good
    refine ⟨colour M w,symmetric M w,?_⟩
    have en : (n:ℝ) < C * scale G + 1 := Nat.ceil_lt_add_one (mul_nonneg cp.le (by linarith))
    have m : (maximum (colour M w) : ℝ) < 2*(n:ℝ) := by exact_mod_cast hw.1
    nlinarith only [m,en,sc,mul_le_mul_of_nonneg_right ck (by linarith : 0 ≤ scale G)]
  · refine ⟨fun _ => false,fun _ => rfl,?_⟩
    have t : maximum (fun _ : G => false) ≤ Fintype.card G :=
      maximumOn_le_iff.mpr (fun A _ _ => card_le_univ A)
    have tt : (maximum (fun _ : G => false) : ℝ) ≤ N :=
      by exact_mod_cast t.trans (le_of_not_ge hn)
    exact tt.trans (nk.trans (le_mul_of_one_le_right kp.le sc))

end PaperII.Power.CoveredCase

namespace PaperII.Power.SolvableCase
universe v

def Simultaneous : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0 < u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G] [Group.IsSolvable G], 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G → ∀ M : Matching G,
      let n := ⌈C * scale G⌉₊
      ((failSet M n).card : ℝ) / Fintype.card (Bits M) ≤ error u n

def Bound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (G : Type v) [Group G] [Fintype G] [Group.IsSolvable G], 2 ≤ Fintype.card G →
    ∃ c : G → Bool, Symm c ∧ (maximum c : ℝ) ≤ K * scale G

theorem simultaneous_prescriptions : Simultaneous.{v} := by
  obtain ⟨C₀,hc,u,hu,t⟩ := CoveredCase.simultaneous_prescriptions.{v}
  refine ⟨C₀,hc,u,hu,fun C hC => ?_⟩
  obtain ⟨N,hN⟩ := t C hC
  exact ⟨N,fun G _ _ hs => hN G (.inl hs)⟩

theorem two_primes : Bound.{v} := by
  obtain ⟨K,hk,h⟩ := CoveredCase.two_primes.{v}
  exact ⟨K,hk,fun G _ _ hs => h G (.inl hs)⟩

end PaperII.Power.SolvableCase
