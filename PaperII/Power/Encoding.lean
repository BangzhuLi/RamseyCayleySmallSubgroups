module

public import PaperII.Power.Slice

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G]

def adjoin (H : Subgroup G) (x : G) := H ⊔ Subgroup.closure {x}
lemma extend (H : Subgroup G) (x : G) (h : x ∉ H) : H < adjoin H x := by
  refine lt_of_le_not_ge le_sup_left ?_
  intro e
  exact h (e (Subgroup.mem_sup_right (Subgroup.mem_closure_singleton_self x)))

lemma within {H P : Subgroup G} {x : G} (h : H ≤ P) (hx : x ∈ P) :
    adjoin H x ≤ P := by
  exact sup_le h ((Subgroup.closure_le P).mpr (Set.singleton_subset_iff.mpr hx))

/-- The tail length is public. Redundant entries need no delimiter. -/
def grow (H : Subgroup G) : (k : ℕ) → (Fin k → G) → Subgroup G
  | 0, _ => H
  | k+1, f => grow (adjoin H (f 0)) k (fun i => f i.succ)

variable [Fintype G]
lemma doubles {H P : Subgroup G} (h : H < P) : 2 * Nat.card H ≤ Nat.card P := by
  obtain ⟨t,e⟩ := Subgroup.card_dvd_of_le h.le
  have ht := Subgroup.card_lt_of_lt h
  rw [e] at ht ⊢
  have lt : 1 < t := Nat.lt_of_mul_lt_mul_left (by simpa using ht : Nat.card H * 1 < Nat.card H * t)
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ lt

omit [Fintype G] in
lemma add_one {H P : Subgroup G} (h : H < P) :
    ∃ x : G, H < adjoin H x ∧ adjoin H x ≤ P := by
  have : ¬ ∀ x ∈ P, x ∈ H := fun e => h.not_ge (fun x hx => e x hx)
  push Not at this
  obtain ⟨x,hx,hx'⟩ := this
  exact ⟨x,extend H x hx',within h.le hx⟩

omit [Fintype G] in
lemma pad (H : Subgroup G) (k : ℕ) : grow H k (fun _ => 1) = H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : adjoin H 1 = H := le_antisymm (within le_rfl H.one_mem) le_sup_left
    rw [grow,e]
    exact ih

theorem tail_code (k : ℕ) {H P : Subgroup G} (le : H ≤ P)
    (size : Nat.card P ≤ 2^k * Nat.card H) :
    ∃ f : Fin k → G, grow H k f = P := by
  induction k generalizing H with
  | zero =>
    simp only [pow_zero,one_mul] at size
    exact ⟨fun _ => 1,le.eq_or_lt.resolve_right (fun h => (Subgroup.card_lt_of_lt h).not_ge size)⟩
  | succ k ih =>
    rcases le.eq_or_lt with rfl|hl
    · exact ⟨_,pad _ _⟩
    obtain ⟨x,hx,sub⟩ := add_one hl
    rw [pow_succ,mul_assoc] at size
    obtain ⟨f,hf⟩ := ih sub (size.trans (Nat.mul_le_mul_left _ (doubles hx)))
    refine ⟨Fin.cons x f,?_⟩
    simpa only [grow,Fin.cons_zero,Fin.cons_succ] using hf

theorem prime_code {p k : ℕ} (hp : p.Prime) (hG : 2 ≤ Fintype.card G)
    {P : Subgroup G} (hP : ∃ a : ℕ, Nat.card P = p^a)
    (size : (Nat.card P : ℝ) ≤ 2^k * L G) :
    ∃ B : Small G p, ∃ f : Fin (k+1) → G, grow B.val (k+1) f = P := by
  let _ : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup G)
  let U := univ.filter fun H : Subgroup G => H ≤ P ∧ (Nat.card H : ℝ) ≤ L G
  have hb : ⊥ ∈ U := mem_filter.mpr ⟨mem_univ _,bot_le,by simpa using one_le_L hG⟩
  obtain ⟨H,hh,mx⟩ := exists_max_image U (fun H => Nat.card H) ⟨_,hb⟩
  obtain ⟨_,le,low⟩ := mem_filter.mp hh
  obtain ⟨a,ha⟩ := hP
  obtain ⟨b,_,e⟩ := (Nat.dvd_prime_pow hp).mp
    (show Nat.card H ∣ p^a by rw [← ha]; exact Subgroup.card_dvd_of_le le)
  refine ⟨⟨H,low,b,e⟩,?_⟩
  rcases le.eq_or_lt with eq|hl
  · exact ⟨_,(pad H _).trans eq⟩
  obtain ⟨x,hx,sub⟩ := add_one hl
  have high : L G < (Nat.card (adjoin H x) : ℝ) := by
    by_contra! hn
    exact (Subgroup.card_lt_of_lt hx).not_ge (mx _ (mem_filter.mpr ⟨mem_univ _,sub,hn⟩))
  have size' : Nat.card P ≤ 2^k * Nat.card (adjoin H x) := by
    exact_mod_cast size.trans (mul_le_mul_of_nonneg_left high.le (by positivity))
  obtain ⟨f,hf⟩ := tail_code k sub size'
  refine ⟨Fin.cons x f,?_⟩
  simpa only [grow,Fin.cons_zero,Fin.cons_succ] using hf

/-- Only the singleton-prime instance of the generation result is needed.
All subgroups are actual embedded subgroups of the original group. -/
def SplitAt (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ I : Subgroup G, ∃ P R : Subgroup G, I = P ⊔ R ∧
    (∃ a : ℕ, Nat.card P = p^a) ∧ (Nat.card R).Coprime p

/-- Precisely the numerical consequence used on J. -/
def CoprimeBound (G : Type*) [Group G] (D t : ℕ) : Prop :=
  ∀ J : Subgroup G, (Nat.card J).Coprime 6 →
    (∀ T : Subgroup G, T ≤ J → (∀ a b : T, Commute a b) → Nat.card T ≤ D^4) →
    Nat.card J ≤ 2^t

abbrev Record (G : Type*) [Group G] [Fintype G] (k t : ℕ) :=
  Small G 2 × Small G 3 × (Fin (k+1) → G) × (Fin (k+1) → G) × (Fin t → G)
def decode {k t : ℕ} (r : Record G k t) : Subgroup G :=
  grow r.1.val _ r.2.2.1 ⊔ grow r.2.1.val _ r.2.2.2.1 ⊔ grow ⊥ _ r.2.2.2.2

def Relevant (I : Subgroup G) (D k : ℕ) : Prop :=
  (Nat.card I : ℝ) ≤ 2^k * L G ∧
  ∃ X : Finset G, X.Nonempty ∧ Admissible X ∧ (cross (elems I) X).card ≤ D * X.card

theorem encode {D k t : ℕ} (hG : 2 ≤ Fintype.card G)
    (h2 : SplitAt G 2) (h3 : SplitAt G 3) (hJ : CoprimeBound G D t)
    (I : Subgroup G) (hi : Relevant I D k) :
    ∃ r : Record G k t, decode r = I := by
  obtain ⟨size,X,hn,hx,hs⟩ := hi
  obtain ⟨P,R,e,p,odd⟩ := h2 I
  obtain ⟨Q,J,e',q,three⟩ := h3 R
  have pr : P ≤ I := e.symm ▸ (show P ≤ P ⊔ R from le_sup_left)
  have ri : R ≤ I := by rw [e]; exact le_sup_right
  have qi : Q ≤ I := le_trans (by rw [e']; exact le_sup_left : Q ≤ R) ri
  have jr : J ≤ R := by rw [e']; exact le_sup_right
  have cp : (Nat.card J).Coprime 6 :=
    (Nat.Coprime.of_dvd_left (Subgroup.card_dvd_of_le jr) odd).mul_right three
  have small : Nat.card J ≤ 2^t := by
    apply hJ J cp
    intro T ht ab
    have ti := (ht.trans jr).trans ri
    have sub : elems T ⊆ elems I := fun _ h => elem_iff.mpr (ti (elem_iff.mp h))
    have ch : cross (elems T) X ⊆ cross (elems I) X :=
      image_mono _ (product_subset_product sub Subset.rfl)
    exact abelian_cap hn hx ab (Nat.Coprime.of_dvd_left (Subgroup.card_dvd_of_le ht) cp)
      ((card_le_card ch).trans hs)
  obtain ⟨A,f,hf⟩ := prime_code Nat.prime_two hG p
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le pr)).trans size)
  obtain ⟨B,g,hg⟩ := prime_code Nat.prime_three hG q
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le qi)).trans size)
  obtain ⟨j,hj⟩ := tail_code t (bot_le : (⊥ : Subgroup G) ≤ J) (by simpa using small)
  refine ⟨(A,B,f,g,j),?_⟩
  change grow A.val _ f ⊔ grow B.val _ g ⊔ grow ⊥ _ j = I
  rw [hf,hg,hj,sup_assoc,← e',← e]

theorem subgroup_count {D k t : ℕ} (hG : 2 ≤ Fintype.card G)
    (h2 : SplitAt G 2) (h3 : SplitAt G 3) (hJ : CoprimeBound G D t) :
    Nat.card {I : Subgroup G // Relevant I D k} ≤
      s G 2 * s G 3 * (Fintype.card G)^(2*(k+1)+t) := by
  let A := {I : Subgroup G // Relevant I D k}
  have ex (I : A) := encode (k := k) hG h2 h3 hJ I.val I.property
  choose f hf using ex
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Nat.card_le_card_of_injective f inj).trans
  simp only [Record,Nat.card_prod,Nat.card_fun,Nat.card_fin,s]
  rw [Nat.card_eq_fintype_card (α := G),two_mul,pow_add,pow_add]
  exact le_of_eq (by ring)
end PaperII.Power
