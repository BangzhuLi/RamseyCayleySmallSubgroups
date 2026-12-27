module

public import PaperII.Families.Upper

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open PaperII.IID

def L (n : ℕ) := Real.logb 2 n

theorem log_est {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.log 2 n ∧ (Nat.log 2 n : ℝ) ≤ L n ∧ L n ≤ 2 * (Nat.log 2 n : ℝ) := by
  have h : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa)
  refine ⟨h,Real.natLog_le_logb n 2,?_⟩
  have he := Nat.lt_floor_add_one (Real.logb 2 n)
  rw [logFloor] at he
  unfold L
  linarith [show (1:ℝ) ≤ Nat.log 2 n by exact_mod_cast h]

theorem rank_round {n r : ℕ} {K : ℝ} (hn : 4 ≤ n) (_hK : 0 ≤ K)
    (hr : (r:ℝ) ≤ K * (L n / Real.logb 2 (L n))) :
    (Nat.log 2 (Nat.log 2 n) + 1) * (r + 1) ≤ Nat.log 2 n * (4 * ⌈K⌉₊ + 1) := by
  let l := Nat.log 2 n
  let t := Nat.log 2 l
  have hl : 2 ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨_,hlo,hhi⟩ := log_est (n := n) (by omega)
  obtain ⟨ht,hlo',_⟩ := log_est hl
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hlog : (t:ℝ) ≤ Real.logb 2 (L n) :=
    hlo'.trans (Real.logb_le_logb_of_le (by norm_num) hl' hlo)
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < Real.logb 2 (L n))] at hr
  have hab : (t:ℝ) * r ≤ (⌈K⌉₊:ℝ) * (2*l) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)).trans
      (hr.trans (mul_le_mul (Nat.le_ceil K) hhi (hl'.le.trans hlo) (Nat.cast_nonneg _)))
  have ha : t * r ≤ ⌈K⌉₊ * (2*l) := by exact_mod_cast hab
  have hb : t+1 ≤ l := Nat.log_lt_self 2 (by omega)
  change (t+1)*(r+1) ≤ l * (4 * ⌈K⌉₊ + 1)
  nlinarith [Nat.mul_le_mul_right r (show t + 1 ≤ 2*t by dsimp [t]; omega)]

def RankBound (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)] : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ j : ℕ, ∀ i ≥ j, (Group.rank (G i) : ℝ) ≤
    K * (L (Nat.card (G i)) / Real.logb 2 (L (Nat.card (G i))))

def Grows (G : ℕ → Type) [∀ i, Finite (G i)] : Prop :=
  ∀ R : ℕ, ∃ i₀ : ℕ, ∀ i ≥ i₀, R ≤ Nat.card (G i)

def Exceeds {G : Type} [Group G] [Finite G] (K : ℝ) (c : Colouring G) : Prop :=
  ∃ A : Finset G, K * L (Nat.card G) < A.card ∧ Bad c A

def RealWhp (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)] : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ i ≥ j,
    (Nat.card {c : Colouring (G i) // Exceeds K c} : ℝ) /
      Nat.card (Colouring (G i)) < ε

theorem colour_card_pos (G : Type) [Group G] [Finite G] :
    0 < (Nat.card (Colouring G) : ℝ) := by
  let _ : Nonempty (Colouring G) := ⟨⟨fun _ => false,fun _ => rfl⟩⟩
  exact_mod_cast Nat.card_pos (α := Colouring G)

theorem subprob {X : Type*} [Finite X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x => ⟨x.val,h x.val x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun z : {x // Q x} => z.val) e))

theorem whp_iff_real (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : Whp G ↔ RealWhp G := by
  obtain ⟨j,hj⟩ := grow 2
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,by exact_mod_cast hC,fun ε hε => ?_⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have hk' := (div_lt_iff₀ hε).mp hk
    obtain ⟨s,hs⟩ := h k
    refine ⟨max s j,fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hi
    have inc : ∀ c : Colouring (G i), Exceeds C c →
        Event (C * Nat.log 2 (Nat.card (G i))) c := by
      rintro c ⟨A,hA,hB⟩
      refine ⟨A,?_,hB⟩
      have hx := (mul_le_mul_of_nonneg_left (log_est (hj i h2)).2.1
        (Nat.cast_nonneg C : (0:ℝ) ≤ C)).trans hA.le
      exact_mod_cast hx
    have hlt := (Nat.mul_le_mul_right k (subprob inc)).trans_lt (hs i h1)
    let a := Nat.card {c : Colouring (G i) // Exceeds C c}
    let b := Nat.card (Colouring (G i))
    have h' : (a:ℝ)*k < b := by exact_mod_cast hlt
    apply (div_lt_iff₀ (colour_card_pos (G i))).mpr
    change (a:ℝ) < ε * b
    nlinarith [mul_lt_mul_of_pos_left h' hε,
      mul_le_mul_of_nonneg_left hk'.le (Nat.cast_nonneg a)]
  · rintro ⟨K,hK,h⟩
    obtain ⟨C,hC⟩ := exists_nat_gt (K*2)
    have hpos : (0:ℝ) < C := by linarith
    refine ⟨C,by exact_mod_cast hpos,fun k => ?_⟩
    obtain ⟨s,hs⟩ := h (1/(k+1)) (by positivity)
    refine ⟨max s j,fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hi
    have inc : ∀ c : Colouring (G i), Event (C * Nat.log 2 (Nat.card (G i))) c →
        Exceeds K c := by
      rintro c ⟨A,hA,hB⟩
      refine ⟨A,?_,hB⟩
      obtain ⟨hl,_,hle⟩ := log_est (hj i h2)
      have hp : (0:ℝ) < Nat.log 2 (Nat.card (G i)) := by exact_mod_cast hl
      apply (mul_le_mul_of_nonneg_left hle hK.le).trans_lt
      rw [← mul_assoc]
      apply (mul_lt_mul_of_pos_right hC hp).trans_le
      exact_mod_cast hA
    have ht := (div_lt_div_iff₀ (colour_card_pos (G i))
      (show (0:ℝ) < k+1 by positivity)).mp (hs i h1)
    rw [one_mul] at ht
    apply (Nat.mul_le_mul (subprob inc) (Nat.le_succ k)).trans_lt
    exact_mod_cast ht

theorem abelian_upper (iid : IndependentBits) (G : ℕ → Type)
    [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) (rank : RankBound G) : RealWhp G := by
  obtain ⟨K,hK,j,hj⟩ := rank
  obtain ⟨t,ht⟩ := grow 4
  apply (whp_iff_real G grow).mp
  refine abelian_sufficient_of_independent_bits iid G grow ⟨4*⌈K⌉₊+1,max j t,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := max_le_iff.mp hi
  exact rank_round (ht i h2) hK (hj i h1)
end PaperII.Families
