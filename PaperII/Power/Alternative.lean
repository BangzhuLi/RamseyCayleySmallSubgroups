module

public import PaperII.Power.Control

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperII.Power
universe v

/-- A purely group-theoretic replacement for two split applications and a
large commuting set. J is a size witness, and need not generate the group.
The paper proof of this alternative is in the audit; this is an open input. -/
def TowerGeneration : Prop :=
  ∀ (G : Type v) [Group G] [Fintype G], ∀ I : Subgroup G,
    ∃ (P Q J F A : Subgroup G) (r : ℕ) (f : Fin r → G),
      (∃ a : ℕ, Nat.card P = 2^a) ∧ (∃ a : ℕ, Nat.card Q = 3^a) ∧
      J ≤ I ∧ (Nat.card J).Coprime 6 ∧ Controls A F ∧ Controls F J ∧
      (∀ x y : A, Commute x y) ∧ 2^r ≤ Nat.card J ∧ I = P ⊔ Q ⊔ grow ⊥ r f

theorem alternative_encode (gen : TowerGeneration.{v}) {G : Type v} [Group G] [Fintype G]
    {j k : ℕ} (hj : 0 < j) (hg : 2 ≤ Fintype.card G) (I : Subgroup G)
    (rel : Relevant I (densityLoss j) k) :
    ∃ r : Record G k (unitCost*j), decode r = I := by
  obtain ⟨size,X,hn,hx,hs⟩ := rel
  obtain ⟨P,Q,J,F,A,r,f,hp,hq,ji,cp,af,fj,ab,weight,eq⟩ := gen G I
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

theorem cheap_of_tower (gen : TowerGeneration.{v}) : AllCheap.{v} unitCost := by
  intro G _ _ hg j hj k
  let A := {I : Subgroup G // Relevant I (densityLoss j) k}
  have ex (I : A) := alternative_encode gen hj hg I.val I.property
  choose f hf using ex
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((hf x).symm.trans ((congrArg decode e).trans (hf y)))
  apply (Nat.card_le_card_of_injective f inj).trans
  simp only [recordCount,Record,Nat.card_prod,Nat.card_fun,Nat.card_fin,s]
  rw [Nat.card_eq_fintype_card (α := G),two_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem simultaneous_prescriptions_of_tower (g : TowerGeneration.{v})
    (d : Descriptions.{v} unitCost) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_covers (covers_of_cheap (cheap_of_tower g) d)

theorem two_primes_of_tower (g : TowerGeneration.{v})
    (d : Descriptions.{v} unitCost) : TwoPrimes.{v} :=
  two_primes_of_covers (covers_of_cheap (cheap_of_tower g) d)

end PaperII.Power
