module

public import PaperII.Families.Slices

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset

theorem weighted_second {I α : Type} [Fintype I] [Nonempty I] [DecidableEq α]
    (P : Finset α) (E : I → Finset α) (w : I → ℕ) {n : ℕ} (hn : 0 < n)
    (sub : ∀ i, E i ⊆ P) (hw : ∀ i, (E i).card * w i = n)
    (h2 : ∀ i, ∑ j, (E i ∩ E j).card * (w i * w j) ≤ 2 * Fintype.card I * n) :
    n ≤ P.card * 2 := by
  let F (x : α) (i : I) := if x ∈ E i then w i else 0
  let Z (x : α) := ∑ i, F x i
  have a : ∑ x ∈ P, Z x = Fintype.card I * n := by
    unfold Z F
    rw [sum_comm]
    have e (i : I) : P.filter (· ∈ E i) = E i := by ext x; exact mem_filter.trans (and_iff_right_of_imp (fun h => sub i h))
    simp_rw [← sum_filter,e,sum_const,smul_eq_mul,hw]
    simp
  have b : ∑ x ∈ P, Z x ^ 2 ≤ Fintype.card I * (2 * Fintype.card I * n) := by
    have row (i j : I) : ∑ x ∈ P, F x i * F x j = (E i ∩ E j).card * (w i * w j) := by
      have e : P.filter (· ∈ E i ∩ E j) = E i ∩ E j := by
        ext x
        exact mem_filter.trans (and_iff_right_of_imp (fun h => sub i (mem_inter.mp h).1))
      have eq (x : α) : F x i * F x j = if x ∈ E i ∩ E j then w i * w j else 0 := by
        by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [F,hi,hj]
      simp_rw [eq,← sum_filter,e,sum_const,smul_eq_mul]
    simp_rw [Z,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply le_trans _ (show ∑ _ : I, 2 * Fintype.card I * n = _ by simp).le
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    simp_rw [row]
    exact h2 i
  have cs := sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) Z
  simp only [one_mul,a,one_pow,sum_const,smul_eq_mul,mul_one] at cs
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card I ^ 2 * n) _ (by positivity)
  calc
    _ = (Fintype.card I * n)^2 := by ring
    _ ≤ _ := cs
    _ ≤ _ := Nat.mul_le_mul_left _ b
    _ = _ := by ring

theorem bit_union {I α : Type} [Fintype I] [Nonempty I] [DecidableEq α]
    (U : Finset α) (S : I → Finset α) (sub : ∀ i, S i ⊆ U)
    (budget : ∀ i, ∑ j, 2^(S i ∩ S j).card ≤ 2 * Fintype.card I) :
    U.powerset.card ≤ (univ.biUnion (fun i => good U (S i))).card * 2 := by
  let n := U.powerset.card
  have hn : 0 < n := by simp [n]
  let w (i : I) := 2^(S i).card
  let E (i : I) := good U (S i)
  have hw (i : I) : (E i).card * w i = n := by
    simp only [E,good_card,w,n,card_powerset,← pow_add,card_sdiff_add_card_eq_card (sub i)]
  apply weighted_second _ E w hn (fun i _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩) hw
  intro i
  have row (j : I) : (E i ∩ E j).card * (w i * w j) = 2^(S i ∩ S j).card * n := by
    have e : (E i ∩ E j).card * n = (E i).card * (E j).card * 2^(S i ∩ S j).card :=
      joint_bits U _ _ (sub i) (sub j)
    apply Nat.eq_of_mul_eq_mul_right hn
    calc
      _ = (E i ∩ E j).card * n * (w i * w j) := by ring
      _ = 2^(S i ∩ S j).card * ((E i).card * w i) * ((E j).card * w j) := by rw [e]; ring
      _ = _ := by rw [hw,hw]
  simp_rw [row,← sum_mul]
  exact Nat.mul_le_mul_right _ (budget i)

end PaperII.Families
