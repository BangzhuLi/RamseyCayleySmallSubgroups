module

public import PaperII.Power.TowerProof

@[expose] public section

/- Restrict the remaining hypothesis to a test
on prescribed 2- and 3-Sylow subgroups of simple sections. -/
noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u
variable {E : Type u} [Group E] [Finite E] {p : ℕ}

/-- All factors are at least p. Their product is the actual index. -/
inductive Packs (p : ℕ) : ℕ → ℕ → Prop
  | nil : Packs p 1 0
  | more {d m k : ℕ} : p ≤ d → Packs p m k → Packs p (d * m) (k+1)

lemma Packs.size {m k : ℕ} (h : Packs p m k) : p^k ≤ m := by
  induction h with
  | nil => simp
  | more h _ ih => rw [pow_succ']; exact Nat.mul_le_mul h ih

lemma jump [hp : Fact p.Prime] (H T : Subgroup E)
    {x : E} (o : orderOf x = p) (hx : x ∈ T) (out : x ∉ H) :
    p ≤ H.relIndex T := by
  have hne : H.relIndex T ≠ 0 := (H.subgroupOf T).index_pos.ne'
  obtain ⟨n,hn,le,mem⟩ := exists_pow_mem_of_relIndex_ne_zero hne hx
  by_contra! lt
  have cp : n.Coprime (orderOf x) := by
    rw [o, Nat.coprime_comm]
    exact hp.out.coprime_iff_not_dvd.mpr
      (fun d => lt.not_ge ((Nat.le_of_dvd hn d).trans le))
  obtain ⟨m,e⟩ := exists_pow_eq_self_of_coprime cp
  exact out (e ▸ H.pow_mem mem.1 m)

omit [Finite E] in
lemma chiefEscape (N : Subgroup E) [N.Normal] (hn : Chief N)
    (H : Subgroup E) (notle : ¬ N ≤ H) (x : N) (nx : x ≠ 1) :
    ∃ g : E, g * (x:E) * g⁻¹ ∉ H := by
  by_contra! h
  have hmem : (x:E) ∈ N ⊓ H.normalCore := ⟨x.property, h⟩
  have ne : N ⊓ H.normalCore ≠ ⊥ := fun e =>
    nx (Subtype.ext (mem_bot.mp (e.le hmem)))
  exact notle ((hn.2 _ inferInstance ne inf_le_left).trans
    (inf_le_right.trans (normalCore_le H)))

theorem chiefComplete [hp : Fact p.Prime] (N : Subgroup E) [N.Normal] (hn : Chief N)
    (x : N) (o : orderOf x = p) (H : Subgroup E) (full : H ⊔ N = ⊤) :
    ∃ (k : ℕ) (w : Fin k → E), Packs p H.index k ∧
      (∀ i, ∃ g : E, w i = g * (x:E) * g⁻¹) ∧
      ∀ T : Subgroup E, H ≤ T → (∀ i, w i ∈ T) → T = ⊤ := by
  by_cases ht : H = ⊤
  · exact ⟨0,Fin.elim0,by rw [ht,index_top]; exact Packs.nil,
      fun i => Fin.elim0 i,fun _ h _ => top_unique (ht.ge.trans h)⟩
  have ne : x ≠ 1 := fun e => hp.out.ne_one (o.symm.trans (by rw [e,orderOf_one]))
  obtain ⟨g,hg⟩ := chiefEscape N hn H
    (fun h => ht ((sup_eq_left.mpr h).symm.trans full)) x ne
  let y := g * (x:E) * g⁻¹
  let T := H ⊔ closure {y}
  have sub : H ≤ T := le_sup_left
  have oy : orderOf y = p :=
    (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (x:E)).trans
      ((orderOf_injective N.subtype N.subtype_injective x).trans o)
  have rel := jump H T oy (mem_sup_right (mem_closure_singleton_self y)) hg
  have lt : T.index < H.index := by
    have l := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hp.out.one_lt rel) T.index_pos
    rwa [one_mul,relIndex_mul_index sub] at l
  obtain ⟨k,w,size,conj,gen⟩ := chiefComplete N hn x o T
    (top_unique (full.ge.trans (sup_le_sup_right sub _)))
  refine ⟨k+1,Fin.cons y w,?_,?_,?_⟩
  · rw [← relIndex_mul_index sub]
    exact Packs.more rel size
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨g,rfl⟩
    | succ j => simpa using conj j
  intro R ht st
  apply gen R
  · exact sup_le ht ((closure_le _).mpr (Set.singleton_subset_iff.mpr (by simpa using st 0)))
  exact fun i => by simpa using st i.succ
termination_by H.index
decreasing_by exact lt

theorem paidComplete (N : Subgroup E) [N.Normal] (hn : Chief N)
    [hp : Fact p.Prime] (pd : p ∣ Nat.card N)
    {l : ℕ} [Fact l.Prime] (cp : l.Coprime 6) (U : Sylow l N)
    (P : Sylow 2 E) (Q : Sylow 3 E) {r : ℕ} (v : Fin r → E ⧸ N)
    (wt : Weight (E ⧸ N) (2^r))
    (gen : Spans (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N)) v)
    (cost : ∀ m k : ℕ, m ∣ Nat.card N → (¬ 2 ∣ m) → (¬ 3 ∣ m) →
       Packs p m k → 2^k ≤ Nat.card (U : Subgroup N)) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  let q := QuotientGroup.mk' N
  choose f hf using fun i => QuotientGroup.mk'_surjective N (v i)
  let H := (P : Subgroup E) ⊔ (Q : Subgroup E) ⊔ closure (Set.range f)
  have ph : (P : Subgroup E) ≤ H := le_sup_left.trans le_sup_left
  have qh : (Q : Subgroup E) ≤ H := le_sup_right.trans le_sup_left
  have full : H.map q = ⊤ := gen _ (map_mono ph) (map_mono qh)
    (fun i => ⟨f i,mem_sup_right (subset_closure (Set.mem_range_self i)),hf i⟩)
  have hj := Subgroup.comap_map_eq q H
  change H.map (QuotientGroup.mk' N) = ⊤ at full
  unfold q at hj
  rw [full,comap_top,QuotientGroup.ker_mk'] at hj
  obtain ⟨a,b⟩ := avoid P Q ph qh
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p pd
  obtain ⟨k,w,c,_,h⟩ := chiefComplete N hn x hx H hj.symm
  have pay := cost H.index k (indexDiv N H full) a b c
  refine ⟨k+r,Fin.append w f,?_,?_⟩
  · obtain ⟨B,s,e,hB⟩ := sylowLift cp N U wt
    rw [pow_add]
    exact ⟨B,s,e,(Nat.mul_le_mul_right _ pay).trans hB⟩
  intro T pt qt xs
  apply h T _ (fun i => by simpa using xs (Fin.castAdd r i))
  refine sup_le (sup_le pt qt) ((closure_le _).mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact (Fin.append_right w f i) ▸ xs (Fin.natAdd k i)
end PaperII.Power.Tower
