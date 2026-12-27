module

public import PaperII.Power.TowerCentral
public import PaperII.Power.TowerIndex
public import PaperII.Power.Alternative

@[expose] public section

noncomputable section
open scoped Classical
open Subgroup
namespace PaperII.Power
universe u v

namespace Tower
variable {G : Type u} [Group G]

lemma intoControls {H : Subgroup G} {A : Subgroup H} (n : A.Normal)
    (c : centralizer (A : Set H) ≤ A) : Controls (A.map H.subtype) H := by
  refine ⟨map_subtype_le _,?_,?_⟩
  · rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨_,n.conj_mem y hy ⟨x,hx⟩,rfl⟩
  · intro x hx comm
    refine ⟨⟨x,hx⟩,c (mem_centralizer_iff.mpr ?_),rfl⟩
    intro y hy
    exact Subtype.ext (comm _ ⟨y,hy,rfl⟩).symm.eq

lemma intoTwoStep {H : Subgroup G} {A : Subgroup H} (h : TwoStep A) :
    TwoStep (A.map H.subtype) := by
  unfold TwoStep
  rw [← Subgroup.map_commutator]
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact congrArg Subtype.val (mem_centralizer_iff.mp (h hx) y hy)

theorem layers [Finite G] (J : Subgroup G) [Group.IsSolvable J] :
    ∃ F A : Subgroup G, Controls A F ∧ Controls F J ∧ ∀ x y : A, Commute x y := by
  obtain ⟨B,nb,b2,cb⟩ := outer J
  let F := B.map J.subtype
  obtain ⟨D,nd,ab,cd⟩ := inner F (twoStepInside (intoTwoStep b2))
  refine ⟨F,D.map F.subtype,intoControls nd cd,intoControls nb cb,?_⟩
  rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
  exact Subtype.ext (congrArg (fun a : F => (a : G)) (mem_centralizer_iff.mp (ab hy) x hx))

lemma spansMap {I : Subgroup G} {P Q : Subgroup I} {r : ℕ} {w : Fin r → I}
    (sp : Spans P Q w) :
    I = P.map I.subtype ⊔ Q.map I.subtype ⊔ grow ⊥ r (fun i => (w i : G)) := by
  let T := P.map I.subtype ⊔ Q.map I.subtype ⊔ grow ⊥ r (fun i => (w i : G))
  have sub : T ≤ I := sup_le (sup_le (map_subtype_le _) (map_subtype_le _))
    ((grow_le _).mpr ⟨bot_le,fun i => (w i).property⟩)
  have full : T.comap I.subtype = ⊤ := sp _
    (map_le_iff_le_comap.mp (le_sup_left.trans le_sup_left))
    (map_le_iff_le_comap.mp (le_sup_right.trans le_sup_left))
    ((grow_le _).mp (show grow ⊥ r (fun i => (w i : G)) ≤ T from le_sup_right)).2
  exact le_antisymm (fun x hx => full.ge (mem_top (⟨x,hx⟩ : I))) sub

def At (I : Subgroup G) : Prop :=
    ∃ (P Q J F A : Subgroup G) (r : ℕ) (f : Fin r → G),
      (∃ a : ℕ, Nat.card P = 2^a) ∧ (∃ a : ℕ, Nat.card Q = 3^a) ∧
      J ≤ I ∧ (Nat.card J).Coprime 6 ∧ Controls A F ∧ Controls F J ∧
      (∀ x y : A, Commute x y) ∧ 2^r ≤ Nat.card J ∧ I = P ⊔ Q ⊔ grow ⊥ r f

theorem packageTower [Finite G] (I : Subgroup G)
    (build : ∀ (P : Sylow 2 I) (Q : Sylow 3 I),
      ∃ (s : ℕ) (w : Fin s → I), Weight I (2^s) ∧ Spans P Q w) : At I := by
  let P : Sylow 2 I := Classical.arbitrary _
  let Q : Sylow 3 I := Classical.arbitrary _
  obtain ⟨r,w,⟨B,sol,cp,le⟩,gen⟩ := build P Q
  let J := B.map I.subtype
  have js : Group.IsSolvable J := Group.isSolvable_of_surjective (I.subtype.subgroupMap_surjective B)
  obtain ⟨F,A,af,fj,ab⟩ := layers J
  have size : Nat.card J = Nat.card B := card_map_of_injective I.subtype_injective
  refine ⟨P.map I.subtype,Q.map I.subtype,J,F,A,r,fun i => (w i : G),
    IsPGroup.iff_card.mp (P.isPGroup.map I.subtype),IsPGroup.iff_card.mp (Q.isPGroup.map I.subtype),
    map_subtype_le _,?_,af,fj,ab,le.trans size.ge,spansMap gen⟩
  rwa [size]

theorem localTower [Finite G] (I : Subgroup G)
    (pairs : Group.IsSolvable I ∨ PairGeneration.{u}) :
    ∃ (P Q J F A : Subgroup G) (r : ℕ) (f : Fin r → G),
      (∃ a : ℕ, Nat.card P = 2^a) ∧ (∃ a : ℕ, Nat.card Q = 3^a) ∧
      J ≤ I ∧ (Nat.card J).Coprime 6 ∧ Controls A F ∧ Controls F J ∧
      (∀ x y : A, Commute x y) ∧ 2^r ≤ Nat.card J ∧ I = P ⊔ Q ⊔ grow ⊥ r f :=
  packageTower I (generate I pairs)

theorem solvableTower [Finite G] (I : Subgroup G) [Group.IsSolvable I] : At I :=
  localTower I (.inl inferInstance)

theorem fewTower [Finite G] (I : Subgroup G) (h : Few (Nat.card I)) : At I :=
  packageTower I (generateReduced I (.inl h))

end Tower

theorem tower_generation_of_pair (pairs : Tower.PairGeneration.{v}) : TowerGeneration.{v} :=
  fun _ _ _ I => Tower.localTower I (.inr pairs)

theorem cheap_of_pair (pairs : Tower.PairGeneration.{v}) : AllCheap.{v} unitCost :=
  cheap_of_tower (tower_generation_of_pair pairs)

theorem two_primes_of_pair (pairs : Tower.PairGeneration.{v}) (d : Descriptions.{v} unitCost) :
    TwoPrimes.{v} :=
  two_primes_of_tower (tower_generation_of_pair pairs) d

theorem simultaneous_prescriptions_of_pair (pairs : Tower.PairGeneration.{v})
    (d : Descriptions.{v} unitCost) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_tower (tower_generation_of_pair pairs) d

theorem tower_generation_of_exceptional (pairs : Tower.ExceptionalPairs.{v}) : TowerGeneration.{v} :=
  fun _ _ _ I => Tower.packageTower I (Tower.generateReduced I (.inr pairs))

theorem cheap_of_exceptional (pairs : Tower.ExceptionalPairs.{v}) : AllCheap.{v} unitCost :=
  cheap_of_tower (tower_generation_of_exceptional pairs)

theorem two_primes_of_exceptional (pairs : Tower.ExceptionalPairs.{v}) (d : Descriptions.{v} unitCost) :
    TwoPrimes.{v} :=
  two_primes_of_tower (tower_generation_of_exceptional pairs) d

theorem simultaneous_prescriptions_of_exceptional (pairs : Tower.ExceptionalPairs.{v})
    (d : Descriptions.{v} unitCost) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_tower (tower_generation_of_exceptional pairs) d

end PaperII.Power
