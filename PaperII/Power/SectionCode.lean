module

public import PaperII.Power.SectionTower
public import PaperII.Power.SquareCode

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace PaperII.Power.Flex
universe v
variable {a : ℕ}

def price (a : ℕ) := squarePrice + a*halfPrice

lemma fits (a j : ℕ) (hj : 0 < j) {b : ℕ} :
    let k := 224*(Nat.log 2 j + 1)
    b ≤ k*(k+1)*(k*(k+1)+1) → cost a b ≤ price a*j := by
  let l := Nat.log 2 j
  let u := l/2
  let k := 224*(l+1)
  let z := k*(k+1)*(k*(k+1)+1)
  have h : k+1 ≤ 225*(l+1) := by unfold k; omega
  have h' : k*(k+1)+1 ≤ (225*(l+1))^2 :=
    (show k*(k+1)+1 ≤ (k+1)^2 by nlinarith).trans (Nat.pow_le_pow_left h _)
  have raw : z ≤ 225^4*(l+1)^4 := by
    calc
      _ ≤ (225*(l+1))^2 * (225*(l+1))^2 :=
        Nat.mul_le_mul ((Nat.le_succ _).trans h') h'
      _ = 225^4 * (l+1)^4 := by ring
  have bound : z ≤ halfPrice*2^u := by
    calc
      z ≤ 225^4*(l+1)^4 := raw
      _ ≤ 225^4 * (2*(u+1))^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold u; omega) _)
      _ ≤ 225^4 * (2^4*(16^4*2^u)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fourth_growth u))
      _ = halfPrice*2^u := by unfold halfPrice; simp only [mul_assoc]
  change b ≤ z → cost a b ≤ price a*j
  intro hb
  have s : 2 * root b ≤ l+1 := by
    have le : (450 * root b)^4 ≤ (225 * (l+1))^4 := by
      rw [mul_pow 225]
      exact (root_spec b).trans (hb.trans raw)
    have := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp le
    omega
  have aux : 2^(root b+u) ≤ j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show root b+u ≤ l by unfold u; omega)).trans (Nat.pow_log_le_self _ hj.ne')
  unfold cost width price
  rw [add_mul,add_mul]
  refine Nat.add_le_add ((Nat.mul_le_mul hb hb).trans (SquareCase.square_exponent j hj)) ?_
  calc
    a*2^(root b)*b ≤ a*2^(root b)*(halfPrice*2^u) :=
      Nat.mul_le_mul_left _ (hb.trans bound)
    _ = a*halfPrice*2^(root b+u) := by rw [pow_add]; ring
    _ ≤ a*halfPrice*j := Nat.mul_le_mul_left _ aux

open Tower Subgroup in
theorem liftToKernel {G : Type v} [Group G] [Fintype G] (h : Local a G) (I : Subgroup G) :
    ∃ (P Q J F A : Subgroup G) (r b : ℕ) (f : Fin r → G),
      (∃ a : ℕ, Nat.card P = 2^a) ∧ (∃ a : ℕ, Nat.card Q = 3^a) ∧
      J ≤ I ∧ (Nat.card J).Coprime 6 ∧ Controls A F ∧ Controls F J ∧
      (∀ x y : A, Commute x y) ∧ 2^b ≤ Nat.card J ∧ r ≤ cost a b ∧
      I = P ⊔ Q ⊔ grow ⊥ r f := by
  let P : Sylow 2 I := Classical.arbitrary _
  let Q : Sylow 3 I := Classical.arbitrary _
  have build : Flex.Built a (P : Subgroup I) Q :=
    generateLocal I (fun S _ _ _ v => h S (IsSection.sub I v)) P Q
  obtain ⟨b,r,w,⟨B,sol,cp,le⟩,pr,gen⟩ := build
  let J := B.map I.subtype
  have js : Group.IsSolvable J := Group.isSolvable_of_surjective (I.subtype.subgroupMap_surjective B)
  obtain ⟨F,A,af,fj,ab⟩ := layers J
  have size : Nat.card J = Nat.card B := card_map_of_injective I.subtype_injective
  refine ⟨P.map I.subtype,Q.map I.subtype,J,F,A,r,b,fun i => (w i : G),
    IsPGroup.iff_card.mp (P.isPGroup.map I.subtype),IsPGroup.iff_card.mp (Q.isPGroup.map I.subtype),
    map_subtype_le _,?_,af,fj,ab,le.trans size.ge,pr,spansMap gen⟩
  rwa [size]

theorem encode {t : ℕ} (ht : price a = t) {G : Type v} [Group G] [Fintype G] (allow : Local a G)
    {j k : ℕ} (hj : 0 < j) (hg : 2 ≤ Fintype.card G) (I : Subgroup G)
    (rel : Relevant I (densityLoss j) k) :
    ∃ r : Record G k (t*j), decode r = I := by
  obtain ⟨size,X,hn,hx,hs⟩ := rel
  obtain ⟨P,Q,J,F,A,r,b,f,hp,hq,ji,cp,af,fj,ab,weight,pr,eq⟩ :=
    liftToKernel allow I
  have aj := af.1.trans fj.1
  have sub : elems A ⊆ elems I := fun _ h => elem_iff.mpr (ji (aj (elem_iff.mp h)))
  have ch : cross (elems A) X ⊆ cross (elems I) X :=
    Finset.image_mono _ (Finset.product_subset_product sub Finset.Subset.rfl)
  have bound := abelian_cap hn hx ab (Nat.Coprime.of_dvd_left (Subgroup.card_dvd_of_le aj) cp)
    ((Finset.card_le_card ch).trans hs)
  have lt := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (weight.trans (control_bound fj (control_bound af (bound.trans (density_log j)))))
  have pay : r ≤ t*j := by rw [← ht]; exact pr.trans (fits a j hj (b:=b) lt)
  obtain ⟨g,eg⟩ := grow_pad f pay
  have pi : P ≤ I := by rw [eq]; exact le_sup_left.trans le_sup_left
  have qi : Q ≤ I := by rw [eq]; exact le_sup_right.trans le_sup_left
  obtain ⟨B,h,eh⟩ := prime_code Nat.prime_two hg hp
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le pi)).trans size)
  obtain ⟨C,l,el⟩ := prime_code Nat.prime_three hg hq
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le qi)).trans size)
  refine ⟨(B,C,h,l,g),?_⟩
  change grow B.val _ h ⊔ grow C.val _ l ⊔ grow ⊥ _ g = I
  rw [eh,el,eg,← eq]

theorem cheap {G : Type v} [Group G] [Fintype G] (allow : Local a G) (hg : 2 ≤ Fintype.card G)
    (j : ℕ) (hj : 0 < j) : Cheap G (price a) j := by
  generalize ht : price a = t
  intro k
  let A := {I : Subgroup G // Relevant I (densityLoss j) k}
  have ex (I : A) := encode ht allow hj hg I.val I.property
  choose f hf using ex
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Nat.card_le_card_of_injective f inj).trans
  simp only [recordCount,Record,Nat.card_prod,Nat.card_fun,Nat.card_fin,s]
  rw [Nat.card_eq_fintype_card (α := G),two_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem allCheap (r : Rest.{v} a) : AllCheap.{v} (price a) :=
  fun _ _ _ => cheap (fun S _ _ _ _ => r S)

open Tower
def Eligible (a : ℕ) (G : Type v) [Group G] : Prop :=
  ∀ (S : Type v) [Group S] [Finite S] [IsSimpleGroup S],
    IsSection G S → ¬ Group.IsSolvable S → 3 < (support6 (Nat.card S)).card →
    Sparse a (Nat.card S) ∨ Arithmetic (cost a) (Nat.card S)

variable {G : Type v} [Group G]

lemma eligibleOfSolvable (a : ℕ) [Group.IsSolvable G] : Eligible a G := by
  rintro S _ _ _ ⟨I,f,hf⟩ ns _
  exact (ns (Group.isSolvable_of_surjective hf)).elim

lemma eligibleOfBound [Finite G] (h : (support6 (Nat.card G)).card ≤ a) : Eligible a G := by
  intro S _ _ _ sec _ big
  exact .inl (small_support (card_pos.mp (by omega))
    ((card_le_card (support_dvd sec.dvd Nat.card_pos.ne')).trans h))

lemma eligibleLocal (h : Eligible a G) : Local a G := by
  intro S _ _ _ sec bad
  exact ((h S sec bad.1 bad.2.1).elim bad.2.2.1 bad.2.2.2).elim

end PaperII.Power.Flex
