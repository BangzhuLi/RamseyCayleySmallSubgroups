module

public import PaperII.Power.Encoding

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G]

/- Deterministic alternative to the inside-cover sampling in §2.6.
Repeated labels are allowed, and are counted with their multiplicity. -/
def row (P : Finset G) (y : G) := P.image (fun x => x⁻¹*y)
def hits {q : ℕ} (P : Finset G) (f : Fin q → G) (y : G) : ℕ :=
  ∑ i, if f i ∈ row P y then 1 else 0

lemma hit_le {q : ℕ} (P : Finset G) (f : Fin q → G) (y : G) : hits P f y ≤ q := by
  unfold hits
  rw [← card_filter]
  simpa using (card_filter_le (univ : Finset (Fin q)) (fun i => f i ∈ row P y))

lemma row_subset {P Y : Finset G} {y : G} (hy : y ∈ Y) : row P y ⊆ cross P Y := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma choose_label {P Y : Finset G} (W : G → ℕ) {d : ℕ} (hp : P.Nonempty)
    (hy : Y.Nonempty) (hd : (cross P Y).card ≤ d) :
    ∃ g ∈ cross P Y, P.card * (∑ y ∈ Y, W y) ≤
      d * (∑ y ∈ Y, if g ∈ row P y then W y else 0) := by
  let D := cross P Y
  let score (g : G) := ∑ y ∈ Y, if g ∈ row P y then W y else 0
  have ne : D.Nonempty := (hp.product hy).image _
  obtain ⟨g,hg,mx⟩ := exists_max_image D score ne
  refine ⟨g,hg,?_⟩
  calc
    _ = ∑ z ∈ D, score z := by
      unfold score
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro y hy'
      rw [sum_ite_mem,inter_eq_right.mpr (row_subset hy'),sum_const,smul_eq_mul,
        row,card_image_of_injective _ (origin_inj y)]
    _ ≤ ∑ _z ∈ D, score g := sum_le_sum mx
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hd

lemma potential {P Y : Finset G} {d : ℕ} (hp : P.Nonempty)
    (hy : Y.Nonempty) (hd : (cross P Y).card ≤ d) (_hv : P.card ≤ d) (q : ℕ) :
    ∃ f : Fin q → G, (∀ i, f i ∈ cross P Y) ∧
      d^q * (∑ y ∈ Y, 2^(q - hits P f y)) ≤ (2*d-P.card)^q * Y.card := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | succ q ih =>
    obtain ⟨f,hf,h⟩ := ih
    let W (y : G) := 2^(q - hits P f y)
    obtain ⟨g,hg,hs⟩ := choose_label W hp hy hd
    let F : Fin (q+1) → G := Fin.cons g f
    refine ⟨F,Fin.cases hg (fun i => by simpa [F] using hf i),?_⟩
    let W' (y : G) := 2^(q+1 - hits P F y)
    have point (y : G) : W' y + (if g ∈ row P y then W y else 0) = 2 * W y := by
      have le := hit_le P f y
      have hh : hits P F y = (if g ∈ row P y then 1 else 0) + hits P f y := by
        unfold hits F
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      unfold W' W
      rw [hh]
      split
      · rw [show q+1-(1+hits P f y) = q-hits P f y by omega,two_mul]
      · rw [zero_add,show q+1-hits P f y = (q-hits P f y)+1 by omega,pow_succ']; simp
    have eq := sum_congr (s₁ := Y) rfl (fun y _ => point y)
    rw [sum_add_distrib,← Finset.mul_sum] at eq
    have step : d * (∑ y ∈ Y, W' y) ≤ (2*d-P.card) * (∑ y ∈ Y, W y) := by
      have e := Nat.mul_sub_right_distrib (2*d) P.card (∑ y ∈ Y, W y)
      rw [e]
      have a := congrArg (fun z : ℕ => d*z) eq
      rw [mul_add,← mul_assoc,mul_comm d 2] at a
      omega
    calc
      _ = d^q * (d * ∑ y ∈ Y, W' y) := by rw [pow_succ,mul_assoc]
      _ ≤ d^q * ((2*d-P.card) * (∑ y ∈ Y, W y)) := Nat.mul_le_mul_left _ step
      _ = (2*d-P.card) * (d^q * ∑ y ∈ Y, W y) := mul_left_comm _ _ _
      _ ≤ (2*d-P.card) * ((2*d-P.card)^q * Y.card) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_succ',mul_assoc]

lemma all_hit {P Y : Finset G} {d q r : ℕ} (hp : P.Nonempty)
    (hy : Y.Nonempty) (hd : (cross P Y).card ≤ d) (hv : P.card ≤ d)
    (hr : r ≤ q) (target : (2*d-P.card)^q * Y.card ≤ d^q * 2^(q-r)) :
    ∃ f : Fin q → G, (∀ i, f i ∈ cross P Y) ∧ ∀ y ∈ Y, r ≤ hits P f y := by
  obtain ⟨f,hf,h⟩ := potential hp hy hd hv q
  refine ⟨f,hf,?_⟩
  intro y hy'
  have dh := (card_pos.mpr hp).trans_le hv
  have a := Nat.le_of_mul_le_mul_left (h.trans target) (pow_pos dh q)
  have b : 2^(q-hits P f y) ≤ 2^(q-r) :=
    (single_le_sum (f := fun y => 2^(q-hits P f y)) (fun _ _ => Nat.zero_le _) hy').trans a
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  omega

def candidates {q : ℕ} (U P : Finset G) (f : Fin q → G) (r : ℕ) :=
  U.filter (fun y => r ≤ hits P f y)

theorem candidates_bound {q : ℕ} (U P : Finset G) (f : Fin q → G) (r : ℕ) :
    (candidates U P f r).card * r ≤ q * P.card := by
  let Z := candidates U P f r
  calc
    _ = ∑ _y ∈ Z, r := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ y ∈ Z, hits P f y := sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ ∑ _i : Fin q, P.card := by
      unfold hits
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← card_filter]
      apply card_le_card_of_injOn (fun y => y*(f i)⁻¹)
      · intro y hy
        obtain ⟨x,hx,e⟩ := mem_image.mp (mem_filter.mp hy).2
        change y*(f i)⁻¹ ∈ P
        rw [← e, show y*(x⁻¹*y)⁻¹ = x by group]; exact hx
      · exact fun _ _ _ _ e => mul_right_cancel e
    _ = _ := by simp

end PaperII.Power
