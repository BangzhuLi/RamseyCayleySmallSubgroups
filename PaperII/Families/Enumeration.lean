module

public import PaperII.Families.Chain

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup PaperII.IID

theorem tab_budget (l : ℕ) (hl : 0 < l) :
    ∃ R t : ℕ, 1 ≤ R ∧ l^3 ≤ R^6 ∧ Nat.log 2 (l^3) ≤ t ∧
      tabCost R t (l^3) ≤ (2^l)^390 := by
  let t := Nat.log 2 l + 1
  let s := Nat.log 2 l / 2
  let R := 2^(s+1)
  have ht : t ≤ 2*(s+1) := by dsimp [t,s]; omega
  have ht' : t ≤ l := Nat.log_lt_self 2 hl.ne'
  have he : l < 2^t := Nat.lt_pow_succ_log_self (by decide) l
  have hl2 : l ≤ R^2 := by
    dsimp [R]
    rw [← pow_mul,Nat.mul_comm (s+1)]
    exact he.le.trans (Nat.pow_le_pow_right (by decide) ht)
  have h1 : R ≤ 2^t := Nat.pow_le_pow_right (by decide) (by dsimp [s,t]; omega)
  have h2 : R * t^2 ≤ 32*l := by
    have h3 : t^2 ≤ 16 * 2^s := by
      have := Nat.pow_le_pow_left ht 2
      nlinarith [square_step s]
    have h4 : 2^s * 2^s ≤ l := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show s+s ≤ Nat.log 2 l by dsimp [s]; omega)).trans (Nat.pow_log_le_self 2 hl.ne')
    dsimp [R]
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (2^s) h3]
  refine ⟨R,3*t,Nat.one_le_pow _ _ (by decide),?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left hl2 3).trans_eq (by rw [← pow_mul])
  · rw [Nat.mul_comm]
    apply Nat.le_of_lt
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [pow_mul]
    exact Nat.pow_lt_pow_left he (by decide)
  have ha : R+1 ≤ 2^(t+1) := by rw [pow_succ]; omega
  have hb : 3*t+1 ≤ 2^(t+2) := by rw [pow_add]; norm_num; omega
  have hc : R*l^3 ≤ 2^(4*t) := by
    apply (Nat.mul_le_mul h1 (Nat.pow_le_pow_left he.le 3)).trans
    rw [← pow_mul,← pow_add,show t+t*3 = 4*t by omega]
  unfold tabCost
  apply (Nat.mul_le_mul ha (Nat.mul_le_mul hb
    (Nat.pow_le_pow_left hc (R*(3*t))))).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem small_one (A : Type) [Group A] [Finite A] : small A 1 ≤ 1 := by
  have h (X : {J : Subgroup A // Nat.card J ≤ 1}) : X.val = ⊥ :=
    card_eq_one.mp (le_antisymm X.property Nat.card_pos)
  let _ : Subsingleton {J : Subgroup A // Nat.card J ≤ 1} :=
    ⟨fun X Y => Subtype.ext ((h X).trans (h Y).symm)⟩
  let X := {J : Subgroup A // Nat.card J ≤ 1}
  have hne : Nonempty X := ⟨⟨⊥,card_bot.le⟩⟩
  exact (Nat.card_eq_one_iff_unique.mpr (show Subsingleton X ∧ Nonempty X from ⟨inferInstance,hne⟩)).le

set_option exponentiation.threshold 512 in
theorem six_cuts (N c : ℕ) (hN : 2 ≤ N) (A : Type) [Group A] [Finite A]
    (hA : Nat.card A ≤ N^5) (hom : HomBound A ((Nat.log 2 N)^3) (N^c)) :
    small A ((Nat.log 2 N)^3) ≤ N^((395+c)*6) := by
  let l := Nat.log 2 N
  let m := l^3
  have hl : 0 < l := (log_est hN).1
  have hm : 1 ≤ m := Nat.one_le_pow _ _ hl
  obtain ⟨R,t,hR,h6,ht,hcost⟩ := tab_budget l hl
  have hb := hcost.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show N ≠ 0 by omega)) 390)
  have go (i : ℕ) : small A (min m (R^i)) ≤ N^((395+c)*i) := by
    induction i with
    | zero => simpa [min_eq_right hm] using small_one A
    | succ i ih =>
      let j := min m (R^i)
      have hj : 1 ≤ j := le_min hm (Nat.one_le_pow _ _ hR)
      have hx : min m (R^(i+1)) ≤ min m (j*R) := by
        rw [pow_succ]
        refine le_min (min_le_left _ _) ?_
        by_cases h : m ≤ R^i
        · exact (min_le_left _ _).trans
            ((min_eq_left h).ge.trans (Nat.le_mul_of_pos_right j hR))
        · dsimp [j]
          rw [min_eq_right (le_of_not_ge h)]
          exact min_le_right _ _
      apply (small_mono A hx).trans
      apply (chain_step hom hj hR ht).trans
      apply (Nat.mul_le_mul (Nat.mul_le_mul ih hA) (Nat.mul_le_mul_right (N^c) hb)).trans
      rw [← pow_add,← pow_add,← pow_add,show (395+c)*i+5+(390+c) = (395+c)*(i+1) by ring]
  simpa only [min_eq_left (show m ≤ R^6 from h6)] using go 6

theorem chain_cover : ChainCover := by
  classical
  intro c
  refine ⟨(395+c)*6,2,?_⟩
  intro N hn A _ _ hA hom
  let m := (Nat.log 2 N)^3
  let S := {H : Subgroup A | Nat.card H ≤ m}
  let _ := Fintype.ofFinite S
  refine ⟨S.toFinset,?_,?_,?_⟩
  · rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact six_cuts N c hn A hA hom
  · exact fun H h => Set.mem_toFinset.mp h
  · exact fun K h => ⟨K,Set.mem_toFinset.mpr h,⟨MulEquiv.refl _⟩⟩

theorem linear_iff_of_bits_box (iid : IndependentBits) (box : UniformBox)
    (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p :=
  linear_iff_of_bits_box_chain iid box chain_cover G p four grow

end PaperII.Families
