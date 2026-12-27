module

public import PaperII.Power.BudgetInterface
public import Ramsey.Growth

@[expose] public section

/-! Universe-polymorphic tree decoding adapted from PaperII.Decode.
A decoded edge can be the quotient of two transmitted names. -/
namespace PaperII.Power.Geo
open Ramsey.Growth Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]
def rev (D : Finset G) := D.image Inv.inv
theorem rev_size (D : Finset G) : (rev D).card ≤ D.card := card_image_le
theorem prod_size (A B : Finset G) : (times A B).card ≤ A.card * B.card :=
  card_image_le.trans (card_product _ _).le

def options (D S R : Finset G) :=
  times (times (times (rev D) D) R) S

def steps (D S : Finset G) (n : ℕ) (R : Finset G) : Finset (Finset G) :=
  if R.card ≤ n then insert R ((options D S R).image (fun x => insert x R)) else ∅

def runs (D S : Finset G) (n : ℕ) : ℕ → Finset G → Finset (Finset G)
  | 0, R => {R}
  | i+1, R => (steps D S n R).biUnion (runs D S n i)

theorem union_cost {α β : Type*} [DecidableEq β] (P : Finset α) (F : α → Finset β)
    {u v : ℕ} (hu : P.card ≤ u) (hv : ∀ x ∈ P, (F x).card ≤ v) :
    (P.biUnion F).card ≤ u * v := by
  have h := sum_le_card_nsmul P (fun x => (F x).card) v hv
  rw [nsmul_eq_mul] at h
  exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right v hu))

theorem runs_cost {D S : Finset G} {n : ℕ} (hn : 2 ≤ n)
    (hd : D.card ≤ n^4) (hs : S.card ≤ n^6) (i : ℕ) (R : Finset G) :
    (runs D S n i R).card ≤ (n^16)^i := by
  induction i generalizing R with
  | zero => simp [runs]
  | succ i ih =>
    rw [runs,pow_succ']
    refine union_cost _ _ ?_ (fun x _ => ih x)
    unfold steps
    split
    next hr =>
      have hh : (options D S R).card ≤ n^15 := by
        calc
          _ ≤ n^4 * n^4 * n * n^6 := (prod_size _ _).trans (Nat.mul_le_mul
            ((prod_size _ _).trans (Nat.mul_le_mul
              ((prod_size _ _).trans (Nat.mul_le_mul ((rev_size _).trans hd) hd)) hr)) hs)
          _ = _ := by ring
      refine (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hh) 1).trans ?_)
      rw [pow_succ n 15]
      have := Nat.mul_le_mul_left (n^15) hn
      have : 0 < n^15 := Nat.pow_pos (by omega)
      omega
    next => simp

def link (A S : Finset G) (p : G → G) (a b : G) : Prop :=
  a ∈ A ∧ b ∈ A ∧ (p a = p b ∨ a⁻¹*b ∈ S)

private theorem child {D S R A : Finset G} {p : G → G}
    (hd : ∀ a ∈ A, a * (p a)⁻¹ ∈ D)
    {a b : G} (ha : a ∈ A) (hb : b ∈ A) (hr : p a ∈ R)
    (hs : a⁻¹*b ∈ S) : p b ∈ options D S R := by
  refine mem_times.mpr ⟨_,mem_times.mpr ⟨_,mem_times.mpr
    ⟨_,mem_image_of_mem Inv.inv (hd b hb),_,hd a ha,rfl⟩,_,hr,rfl⟩,_,hs,?_⟩
  simp [mul_assoc]

theorem recover {A B D S : Finset G} {p : G → G} {n : ℕ}
    (hd : ∀ a ∈ A, a * (p a)⁻¹ ∈ D) (hb : B ⊆ A)
    (hi : ∀ g ∈ S, g⁻¹ ∈ S) (x : G) (_hx : x ∈ B)
    (hc : ∀ y ∈ B, Relation.EqvGen (link A S p) x y)
    (hs : (A.image p).card ≤ n) (i : ℕ) (R : Finset G)
    (hr : R ⊆ A.image p) (hxr : p x ∈ R)
    (ht : (A.image p).card ≤ R.card + i) :
    ∃ Q ∈ runs D S n i R, Q.card ≤ n ∧ B ⊆ times D Q := by
  have hsize := (card_le_card hr).trans hs
  have finish (h : ∀ y ∈ B, p y ∈ R) : B ⊆ times D R := by
    intro y hy
    exact mem_times.mpr ⟨_,hd y (hb hy),_,h y hy,by simp [mul_assoc]⟩
  induction i generalizing R with
  | zero =>
    have e : R = A.image p := eq_of_subset_of_card_le hr (by omega)
    exact ⟨R,by simp [runs],hsize,finish (fun y hy => e.symm ▸ mem_image_of_mem p (hb hy))⟩
  | succ i ih =>
    rw [runs]
    by_cases h : ∃ a ∈ A, p a ∉ R ∧ p a ∈ options D S R
    · obtain ⟨a,ha,hout,hop⟩ := h
      have hsub := insert_subset (mem_image_of_mem p ha) hr
      obtain ⟨Q,hQ,hc',hs'⟩ := ih (insert (p a) R) hsub (mem_insert_of_mem hxr)
        (by rw [card_insert_of_notMem hout]; omega) ((card_le_card hsub).trans hs)
        (by
          intro h' y hy
          exact mem_times.mpr ⟨_,hd y (hb hy),_,h' y hy,by simp [mul_assoc]⟩)
      have hm : insert (p a) R ∈ steps D S n R := by
        rw [steps,ite_eq_left hsize]
        exact mem_insert_of_mem (mem_image_of_mem _ hop)
      exact ⟨Q,mem_biUnion.mpr ⟨_,hm,hQ⟩,hc',hs'⟩
    · have move {a b : G} (e : link A S p a b) : p a ∈ R ↔ p b ∈ R := by
        obtain ⟨ha,hb',he⟩ := e
        rcases he with he|he
        · rw [he]
        exact ⟨fun hr => by_contra fun hn => h ⟨b,hb',hn,child hd ha hb' hr he⟩,
          fun hr => by_contra fun hn => h ⟨a,ha,hn,child hd hb' ha hr (by simpa using hi _ he)⟩⟩
      have reach {a b : G} (e : Relation.EqvGen (link A S p) a b) : p a ∈ R ↔ p b ∈ R := by
        induction e with
        | refl => exact Iff.rfl
        | rel a b e => exact move e
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
      have allB : ∀ y ∈ B, p y ∈ R := fun y hy => (reach (hc y hy)).mp hxr
      have idle (k : ℕ) : R ∈ runs D S n k R := by
        induction k with
        | zero => simp [runs]
        | succ k ih =>
          rw [runs]
          exact mem_biUnion.mpr ⟨R,by simp [steps,hsize],ih⟩
      exact ⟨R,mem_biUnion.mpr ⟨R,by simp [steps,hsize],idle i⟩,hsize,finish allB⟩
end
end PaperII.Power.Geo
