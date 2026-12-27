module

public import PaperII.Power.SquareTower

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace PaperII.Power
universe v
def halfPrice : ℕ := 225^4 * 2^4 * 16^4
def squarePrice : ℕ := halfPrice * halfPrice

namespace SquareCase
lemma square_exponent (j : ℕ) (hj : 0 < j) :
    let k := 224*(Nat.log 2 j + 1)
    let z := k*(k+1)*(k*(k+1)+1)
    z*z ≤ squarePrice*j := by
  let l := Nat.log 2 j
  let u := l/2
  let k := 224*(l+1)
  let z := k*(k+1)*(k*(k+1)+1)
  have h : k+1 ≤ 225*(l+1) := by unfold k; omega
  have h' : k*(k+1)+1 ≤ (225*(l+1))^2 :=
    (show k*(k+1)+1 ≤ (k+1)^2 by nlinarith).trans (Nat.pow_le_pow_left h _)
  have bound : z ≤ halfPrice*2^u := by
    calc
      _ ≤ (225*(l+1))^2 * (225*(l+1))^2 :=
        Nat.mul_le_mul ((Nat.le_succ _).trans h') h'
      _ = 225^4 * (l+1)^4 := by ring
      _ ≤ 225^4 * (2*(u+1))^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold u; omega) _)
      _ ≤ 225^4 * (2^4*(16^4*2^u)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fourth_growth u))
      _ = halfPrice*2^u := by unfold halfPrice; simp only [mul_assoc]
  calc
    z*z ≤ halfPrice*2^u*(halfPrice*2^u) := Nat.mul_le_mul bound bound
    _ = squarePrice * 2^(u+u) := by rw [pow_add]; unfold squarePrice; ring
    _ ≤ squarePrice * 2^l :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold u; omega))
    _ ≤ squarePrice*j := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hj.ne')

def Local (G : Type v) [Group G] : Prop :=
  Group.IsSolvable G ∨ Tower.Residue.{v} (Nat.card G)

open Tower Subgroup in
theorem liftToKernel {G : Type v} [Group G] [Fintype G] (h : Local G) (I : Subgroup G) :
    ∃ (P Q J F A : Subgroup G) (r b : ℕ) (f : Fin r → G),
      (∃ a : ℕ, Nat.card P = 2^a) ∧ (∃ a : ℕ, Nat.card Q = 3^a) ∧
      J ≤ I ∧ (Nat.card J).Coprime 6 ∧ Controls A F ∧ Controls F J ∧
      (∀ x y : A, Commute x y) ∧ 2^b ≤ Nat.card J ∧ r ≤ sqCost b ∧
      I = P ⊔ Q ⊔ grow ⊥ r f := by
  let P : Sylow 2 I := Classical.arbitrary _
  let Q : Sylow 3 I := Classical.arbitrary _
  have build : Built (P : Subgroup I) Q := by
    rcases h with sol | res
    · let _ := sol
      obtain ⟨k,w,hk,g⟩ := generate I (.inl inferInstance) P Q
      exact ⟨k,k,w,hk,by unfold sqCost; nlinarith,g⟩
    exact squareGenerate I (residueDvd res I.card_subgroup_dvd_card) P Q
  obtain ⟨b,r,w,⟨B,sol,cp,le⟩,pr,gen⟩ := build
  let J := B.map I.subtype
  have js : Group.IsSolvable J := Group.isSolvable_of_surjective (I.subtype.subgroupMap_surjective B)
  obtain ⟨F,A,af,fj,ab⟩ := layers J
  have size : Nat.card J = Nat.card B := card_map_of_injective I.subtype_injective
  refine ⟨P.map I.subtype,Q.map I.subtype,J,F,A,r,b,fun i => (w i : G),
    IsPGroup.iff_card.mp (P.isPGroup.map I.subtype),IsPGroup.iff_card.mp (Q.isPGroup.map I.subtype),
    map_subtype_le _,?_,af,fj,ab,le.trans size.ge,pr,spansMap gen⟩
  rwa [size]

theorem encode {G : Type v} [Group G] [Fintype G] (allow : Local G)
    {j k : ℕ} (hj : 0 < j) (hg : 2 ≤ Fintype.card G) (I : Subgroup G)
    (rel : Relevant I (densityLoss j) k) :
    ∃ r : Record G k (squarePrice*j), decode r = I := by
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
  obtain ⟨g,eg⟩ := grow_pad f (pr.trans ((Nat.mul_le_mul lt lt).trans (square_exponent j hj)))
  have pi : P ≤ I := by rw [eq]; exact le_sup_left.trans le_sup_left
  have qi : Q ≤ I := by rw [eq]; exact le_sup_right.trans le_sup_left
  obtain ⟨B,h,eh⟩ := prime_code Nat.prime_two hg hp
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le pi)).trans size)
  obtain ⟨C,l,el⟩ := prime_code Nat.prime_three hg hq
    ((Nat.cast_le.mpr (Subgroup.card_le_of_le qi)).trans size)
  refine ⟨(B,C,h,l,g),?_⟩
  change grow B.val _ h ⊔ grow C.val _ l ⊔ grow ⊥ _ g = I
  rw [eh,el,eg,← eq]

theorem cheap {G : Type v} [Group G] [Fintype G] (allow : Local G) (hg : 2 ≤ Fintype.card G)
    (j : ℕ) (hj : 0 < j) : Cheap G squarePrice j := by
  intro k
  let A := {I : Subgroup G // Relevant I (densityLoss j) k}
  have ex (I : A) := encode allow hj hg I.val I.property
  choose f hf using ex
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Nat.card_le_card_of_injective f inj).trans
  simp only [recordCount,Record,Nat.card_prod,Nat.card_fun,Nat.card_fin,s]
  rw [Nat.card_eq_fintype_card (α := G),two_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

end SquareCase

theorem cheap_of_remaining (h : Tower.Remaining.{v}) : AllCheap.{v} squarePrice :=
  fun _ _ _ => SquareCase.cheap (.inr (h.localize _))

theorem two_primes_of_remaining_with (h : Tower.Remaining.{v}) (d : Descriptions.{v} squarePrice) :
    TwoPrimes.{v} :=
  two_primes_of_covers (covers_of_cheap (cheap_of_remaining h) d)

theorem simultaneous_prescriptions_of_remaining_with (h : Tower.Remaining.{v})
    (d : Descriptions.{v} squarePrice) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_covers (covers_of_cheap (cheap_of_remaining h) d)
end PaperII.Power
