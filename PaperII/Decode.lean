module

public import PaperII.Pieces
public import Ramsey.ProperRefine
public import Ramsey.Growth
public import Ramsey.Tree

@[expose] public section

namespace PaperII.IID
open Ramsey Ramsey.Growth Ramsey.Transfer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {G : Type} [Group G] [DecidableEq G]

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

theorem union_cost {α β : Type} [DecidableEq β] (P : Finset α) (F : α → Finset β)
    {u v : ℕ} (hu : P.card ≤ u) (hv : ∀ x ∈ P, (F x).card ≤ v) :
    (P.biUnion F).card ≤ u * v := by
  have h := sum_le_card_nsmul P (fun x => (F x).card) v hv
  rw [nsmul_eq_mul] at h
  exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right v hu))

theorem runs_cost {D S : Finset G} {n : ℕ} (hn : 2 ≤ n)
    (hd : D.card ≤ n^4) (hs : S.card ≤ n) (i : ℕ) (R : Finset G) :
    (runs D S n i R).card ≤ (n^11)^i := by
  induction i generalizing R with
  | zero => simp [runs]
  | succ i ih =>
    rw [runs,pow_succ']
    refine union_cost _ _ ?_ (fun x _ => ih x)
    unfold steps
    split
    next hr =>
      have hh : (options D S R).card ≤ n^10 := by
        calc
          _ ≤ n^4 * n^4 * n * n := (prod_size _ _).trans (Nat.mul_le_mul
            ((prod_size _ _).trans (Nat.mul_le_mul
              ((prod_size _ _).trans (Nat.mul_le_mul ((rev_size _).trans hd) hd)) hr)) hs)
          _ = _ := by ring
      refine (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hh) 1).trans ?_)
      rw [pow_succ n 10]
      have := Nat.mul_le_mul_left (n^10) hn
      have : 0 < n^10 := Nat.pow_pos (by omega)
      omega
    next => simp

def link (A S : Finset G) (p : G → G) (a b : G) : Prop :=
  a ∈ A ∧ b ∈ A ∧ (p a = p b ∨ a⁻¹*b ∈ S)

theorem piece_giant {A : Finset G} {j : ℕ} (p : G → G)
    (hm : 64 ≤ A.card) (hj : 1 ≤ j) (hja : j ≤ A.card)
    (hd : (diff A).card ≤ j * A.card) :
    ∃ B S, B ⊆ A ∧ A.card ≤ 4*B.card ∧ S.Nonempty ∧
      S.card ≤ 1+2*(400*j+1536*(Nat.log 2 (A.image p).card+1)) ∧
      (∀ g ∈ S, g⁻¹ ∈ S) ∧
      ∀ x ∈ B, ∀ y ∈ B, Relation.EqvGen (link A S p) x y := by
  obtain ⟨f,h,he⟩ := Proper.refine_diff A j hj hja hd
  obtain ⟨B,T,hb,hbc,_,ht,hrel⟩ := Pieces.giant p h hm hj
  let U := T.image Prod.fst
  let S := insert (1:G) (U ∪ rev U)
  refine ⟨B,S,hb,hbc,⟨1,mem_insert_self ..⟩,?_,?_,?_⟩
  · have hu : U.card ≤ T.card := card_image_le
    have hv := (card_union_le U (rev U)).trans (Nat.add_le_add hu ((rev_size _).trans hu))
    exact (card_insert_le _ _).trans (by omega)
  · intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · simp [S]
    apply mem_insert_of_mem
    rcases mem_union.mp hg with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (by simpa using hx)
  · intro x hx y hy
    refine Relation.EqvGen.mono ?_ _ _ (hrel x hx y hy)
    intro a b h
    refine ⟨h.1,h.2.1,?_⟩
    rcases h.2.2 with h | h
    · exact Or.inr (mem_insert_of_mem (mem_union_left _
        (mem_image.mpr ⟨f a b,h,he a b⟩)))
    exact Or.inl h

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
end PaperII.IID
