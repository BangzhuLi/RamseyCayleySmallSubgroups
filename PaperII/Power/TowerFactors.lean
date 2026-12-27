module

public import PaperII.Power.TowerLift

@[expose] public section

noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

/-- Exact group-theoretic input, with no restrictions on the simple groups. -/
def PairGeneration : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    ∃ a b : S, Subgroup.closure {a,b} = ⊤

/-- A simple quotient obtained by taking a maximal proper normal subgroup. -/
lemma simpleImage (E : Type u) [Group E] [Finite E] [Nontrivial E] :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S)
      (f : E →* S), Function.Surjective f := by
  obtain ⟨M,⟨nm,sm⟩,mx⟩ := (Set.toFinite {K : Subgroup E | K.Normal ∧ K ≠ ⊤}).exists_maximal
    ⟨⊥,inferInstanceAs (⊥ : Subgroup E).Normal,bot_ne_top⟩
  let q := QuotientGroup.mk' M
  have hq := QuotientGroup.mk'_surjective M
  have nt : Nontrivial (E ⧸ M) := QuotientGroup.nontrivial_iff.mpr sm
  refine ⟨E ⧸ M,_,inferInstance,⟨?_⟩,q,hq⟩
  intro H nH
  by_cases h : H.comap q = ⊤
  · right
    exact comap_injective hq (h.trans (Subgroup.comap_top q).symm)
  left
  have mh : M ≤ H.comap q := (QuotientGroup.ker_mk' M).ge.trans (ker_le_comap q H)
  apply comap_injective hq
  rw [MonoidHom.comap_bot,QuotientGroup.ker_mk']
  exact le_antisymm (mx ⟨nH.comap q,h⟩ mh) mh

def Chief (N : Subgroup E) : Prop :=
  N ≠ ⊥ ∧ ∀ K : Subgroup E, K.Normal → K ≠ ⊥ → K ≤ N → N ≤ K

/-- One fixed simple image detects every nonzero normal subgroup of N
after some ambient conjugation. No direct product structure is needed. -/
lemma detect (N : Subgroup E) [N.Normal] (h : Chief N) [IsSimpleGroup D]
    (q : N →* D) (hq : Function.Surjective q)
    (K : Subgroup N) [nK : K.Normal] (hk : K ≠ ⊥) :
    ∃ f : N →* D, K.map f = ⊤ := by
  by_contra bad
  have allg (g : E) : K ≤ (q.comp (MulAut.conjNormal g).toMonoidHom).ker := by
    let f := q.comp (MulAut.conjNormal g).toMonoidHom
    have hF : (K.map f).Normal := nK.map f (hq.comp (MulAut.conjNormal g).surjective)
    exact (Subgroup.map_eq_bot_iff K).mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.map f)).resolve_right (fun e => bad ⟨f,e⟩))
  let R := (q.ker.map N.subtype).normalCore
  have kr : K.map N.subtype ≤ R := by
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨MulAut.conjNormal g x,allg g hx,rfl⟩
  have rn : R ≠ ⊥ := by
    intro e
    apply hk
    apply map_injective N.subtype_injective
    rw [Subgroup.map_bot]
    exact bot_unique (kr.trans e.le)
  have rc : R ≤ q.ker.map N.subtype := normalCore_le _
  have nr := (h.2 R inferInstance rn (rc.trans (map_subtype_le _))).trans rc
  have eq : q.ker = ⊤ := by
    apply map_injective N.subtype_injective
    rw [Subgroup.map_top,subtype_range]
    exact le_antisymm (map_subtype_le _) nr
  have e := (Subgroup.map_eq_bot_iff (⊤ : Subgroup N) (f := q)).mpr eq.ge
  rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hq] at e
  exact top_ne_bot e

lemma pairTest (a b : D) (h : closure {a,b} = ⊤)
    (H : Subgroup D) (ha : a ∈ H) (hb : b ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← h,closure_le]
  exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)

lemma cutCard (f : E →* D) (K : Subgroup E) (h : K.map f = ⊤) :
    Nat.card K = Nat.card (K ⊓ f.ker : Subgroup E) * Nat.card D := by
  have hf : Function.Surjective (f.comp K.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,subtype_range,h]
  rw [fullCard _ hf]
  have e : (f.comp K.subtype).ker = f.ker.subgroupOf K := rfl
  rw [e, ← card_map_of_injective (K := f.ker.subgroupOf K) K.subtype_injective,
    subgroupOf_map_subtype,inf_comm]

/-- Iterating simple images gives both the exact order and a generator count.
All subgroups and all test subgroups in this induction stay in E. -/
lemma peel [Finite E] [IsSimpleGroup D] (a b : D) (ab : closure {a,b} = ⊤)
    (cover : ∀ K : Subgroup E, K.Normal → K ≠ ⊥ → ∃ f : E →* D, K.map f = ⊤)
    (K : Subgroup E) (nk : K.Normal) :
    ∃ (t : ℕ) (w : Fin (2*t) → E), Nat.card K = Nat.card D ^ t ∧
      ∀ H : Subgroup E, (∀ i, w i ∈ H) → K ≤ H := by
  by_cases e : K = ⊥
  · exact ⟨0,fun _ => 1,by rw [e,card_bot,pow_zero],fun _ _ => e.le.trans bot_le⟩
  obtain ⟨f,hf⟩ := cover K nk e
  have lt : K ⊓ f.ker < K := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    exact top_ne_bot (hf.symm.trans ((Subgroup.map_eq_bot_iff K).mpr (h.trans inf_le_right)))
  obtain ⟨t,w,card,gen⟩ := peel a b ab cover (K ⊓ f.ker) inferInstance
  obtain ⟨x,hx,ex⟩ := show a ∈ K.map f by rw [hf]; exact mem_top _
  obtain ⟨y,hy,ey⟩ := show b ∈ K.map f by rw [hf]; exact mem_top _
  refine ⟨t+1,Fin.append (n := 2) w (Fin.cons x (Fin.cons y Fin.elim0)),?_,?_⟩
  · rw [cutCard f K hf,card,pow_succ]
  · intro H hw
    have i : K ⊓ f.ker ≤ H := gen H (fun j => by simpa using hw (Fin.castAdd 2 j))
    intro z hz
    have im' : (K ⊓ H : Subgroup E).map f = ⊤ := by
      apply pairTest a b ab
      · exact ⟨x,⟨hx,by simpa using hw (Fin.natAdd (2*t) (0 : Fin 2))⟩,ex⟩
      · exact ⟨y,⟨hy,by simpa using hw (Fin.natAdd (2*t) (1 : Fin 2))⟩,ey⟩
    obtain ⟨v,⟨kv,hv⟩,ev⟩ := show f z ∈ (K ⊓ H : Subgroup E).map f by rw [im']; exact mem_top _
    exact (H.mul_mem_cancel_right (H.inv_mem hv)).mp (show z*v⁻¹ ∈ H from
      i ⟨K.mul_mem hz (K.inv_mem kv),by change f (z*v⁻¹) = 1; rw [map_mul,map_inv,ev,mul_inv_cancel]⟩)
termination_by Nat.card K
decreasing_by exact Subgroup.card_lt_of_lt lt


lemma solvablePair (S : Type u) [Group S] [IsSimpleGroup S] [Group.IsSolvable S] :
    ∃ a b : S, closure {a,b} = ⊤ := by
  obtain ⟨x,hx⟩ := exists_ne (1 : S)
  let H := closure ({x,x} : Set S)
  have n : H.Normal := by
    refine ⟨fun y hy z => ?_⟩
    rwa [IsSimpleGroup.comm_iff_isSolvable.mpr (inferInstance : Group.IsSolvable S) z y,
      mul_inv_cancel_right]
  exact ⟨x,x,(IsSimpleGroup.eq_bot_or_eq_top_of_normal H).resolve_left
    (fun e => hx (mem_bot.mp (e.le (subset_closure (Set.mem_insert _ _)))))⟩

lemma chiefCostWith [Finite E]
    (N : Subgroup E) [N.Normal] (hn : Chief N)
    (pairs : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (q : N →* S),
      Function.Surjective q → ∃ a b : S, closure {a,b} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (pd : p ∣ Nat.card N) (pl : 4 ≤ p)
    (P : Sylow p N) :
    ∃ (k : ℕ) (w : Fin k → N), 2^k ≤ Nat.card (P : Subgroup N) ∧
      ∀ H : Subgroup N, (∀ i, w i ∈ H) → H = ⊤ := by
  have nt : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hn.1
  obtain ⟨S,g,fin,simple,q,hq⟩ := simpleImage N
  have ex := pairs S q hq
  obtain ⟨a,b,hab⟩ := ex
  obtain ⟨t,w,size,gen⟩ := peel a b hab
    (fun K _ hk => detect N hn q hq K hk) ⊤ inferInstance
  rw [card_top] at size
  rw [size] at pd
  have small := hp.out.dvd_of_dvd_pow pd
  have large := P.pow_dvd_card_of_pow_dvd_card
    (show p^t ∣ Nat.card N by rw [size]; exact pow_dvd_pow_of_dvd small _)
  refine ⟨2*t,w,?_,fun H hw => top_unique (gen H hw)⟩
  rw [pow_mul]
  exact (Nat.pow_le_pow_left pl t).trans (Nat.le_of_dvd Nat.card_pos large)

lemma chiefCost [Finite E] (pairs : Group.IsSolvable E ∨ PairGeneration.{u})
    (N : Subgroup E) [N.Normal] (hn : Chief N)
    {p : ℕ} [hp : Fact p.Prime] (pd : p ∣ Nat.card N) (pl : 4 ≤ p)
    (P : Sylow p N) :
    ∃ (k : ℕ) (w : Fin k → N), 2^k ≤ Nat.card (P : Subgroup N) ∧
      ∀ H : Subgroup N, (∀ i, w i ∈ H) → H = ⊤ := by
  apply chiefCostWith N hn _ pd pl P
  intro S _ _ _ q hq
  rcases pairs with sol|pair
  · have := Group.isSolvable_of_surjective hq
    exact solvablePair S
  exact pair S

end PaperII.Power.Tower
