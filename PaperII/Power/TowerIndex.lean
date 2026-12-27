module

public import PaperII.Power.TowerGenerators

@[expose] public section

noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

/-- At most two distinct prime divisors outside {2,3}. The two slots
can repeat and can contain primes that do not divide the order. -/
def Few (n : ℕ) :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p.Coprime 6 ∧ q.Coprime 6 ∧
    ∀ l : ℕ, l.Prime → l ∣ n → l ≠ 2 → l ≠ 3 → l = p ∨ l = q

def ExceptionalPairs : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ Group.IsSolvable S → ¬ Few (Nat.card S) → ∃ a b : S, closure {a,b} = ⊤

lemma fewDvd {m n : ℕ} (d : m ∣ n) (h : Few n) : Few m := by
  obtain ⟨p,q,a,b,c,e,h⟩ := h
  exact ⟨p,q,a,b,c,e,fun l hl dl => h l hl (dl.trans d)⟩

lemma fewPower {m n : ℕ} (h : Few m) : Few (m^n) := by
  obtain ⟨p,q,a,b,c,e,h⟩ := h
  exact ⟨p,q,a,b,c,e,fun l hl dl => h l hl (hl.dvd_of_dvd_pow dl)⟩

/-- The simple factor order calculation, without any generation input. -/
lemma orderPeel [Finite E] (D : Type v) [Group D] [Nontrivial D]
    (cover : ∀ K : Subgroup E, K.Normal → K ≠ ⊥ → ∃ f : E →* D, K.map f = ⊤)
    (K : Subgroup E) (nk : K.Normal) :
    ∃ t : ℕ, Nat.card K = Nat.card D ^ t := by
  by_cases e : K = ⊥
  · exact ⟨0,by rw [e,card_bot,pow_zero]⟩
  obtain ⟨f,hf⟩ := cover K nk e
  have lt : K ⊓ f.ker < K := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    exact top_ne_bot (hf.symm.trans ((Subgroup.map_eq_bot_iff K).mpr (h.trans inf_le_right)))
  obtain ⟨t,card⟩ := orderPeel D cover (K ⊓ f.ker) inferInstance
  exact ⟨t+1,by rw [cutCard f K hf,card,pow_succ]⟩
termination_by Nat.card K
decreasing_by exact Subgroup.card_lt_of_lt lt

lemma avoid [Finite E] {H : Subgroup E} (P : Sylow 2 E) (Q : Sylow 3 E)
    (ph : (P : Subgroup E) ≤ H) (qh : (Q : Subgroup E) ≤ H) :
    (¬ 2 ∣ H.index) ∧ (¬ 3 ∣ H.index) :=
  ⟨fun d => P.not_dvd_index (d.trans (index_dvd_of_le ph)),
   fun d => Q.not_dvd_index (d.trans (index_dvd_of_le qh))⟩

/-- Every proper extension has relative index at least four. -/
lemma complete [Finite E] (H : Subgroup E) (a : ¬ 2 ∣ H.index) (b : ¬ 3 ∣ H.index) :
    ∃ (k : ℕ) (w : Fin k → E), 4^k ≤ H.index ∧
      ∀ T : Subgroup E, H ≤ T → (∀ i, w i ∈ T) → T = ⊤ := by
  by_cases ht : H = ⊤
  · exact ⟨0,fun _ => 1,by rw [pow_zero]; exact H.index_pos,
      fun _ h _ => top_unique (ht.ge.trans h)⟩
  have out : ∃ x : E, x ∉ H := by
    by_contra! h
    exact ht (top_unique (fun x _ => h x))
  obtain ⟨x,hx⟩ := out
  let B := H ⊔ closure {x}
  have sub : H ≤ B := le_sup_left
  have d := index_dvd_of_le sub
  have rel : 4 ≤ H.relIndex B := by
    have ne : H.relIndex B ≠ 1 := fun e => hx
      (relIndex_eq_one.mp e (mem_sup_right (mem_closure_singleton_self x)))
    have pos : 0 < H.relIndex B := (H.subgroupOf B).index_pos
    have hd := relIndex_dvd_index_of_le sub
    have n2 : H.relIndex B ≠ 2 := fun e => a (e ▸ hd)
    have n3 : H.relIndex B ≠ 3 := fun e => b (e ▸ hd)
    omega
  have lt : B.index < H.index := by
    have l := Nat.mul_lt_mul_of_pos_right (show 1 < H.relIndex B by omega) B.index_pos
    rwa [one_mul,relIndex_mul_index sub] at l
  obtain ⟨k,w,size,g⟩ := complete B (fun h => a (h.trans d)) (fun h => b (h.trans d))
  refine ⟨k+1,Fin.cons x w,?_,?_⟩
  · rw [pow_succ',← relIndex_mul_index sub]
    exact Nat.mul_le_mul rel size
  intro T ht st
  apply g T
  · exact sup_le ht ((closure_le _).mpr (Set.singleton_subset_iff.mpr (by simpa using st 0)))
  exact fun i => by simpa using st i.succ
termination_by H.index
decreasing_by exact lt

lemma dominates [Finite E] {m : ℕ} (h : Few (Nat.card E))
    (dm : m ∣ Nat.card E) (a : ¬ 2 ∣ m) (b : ¬ 3 ∣ m) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (U : Sylow p E),
      p.Coprime 6 ∧ m ≤ Nat.card (U : Subgroup E) ^ 2 := by
  obtain ⟨p,q,hp,hq,cp,cq,l⟩ := h
  have fp : Fact p.Prime := ⟨hp⟩
  have fq : Fact q.Prime := ⟨hq⟩
  let P : Sylow p E := Classical.arbitrary _
  let Q : Sylow q E := Classical.arbitrary _
  have dvd : m ∣ Nat.card (P : Subgroup E) * Nat.card (Q : Subgroup E) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k hr d
    by_cases z : k = 0
    · rw [z,pow_zero]; exact one_dvd _
    have rm := (dvd_pow_self r z).trans d
    rcases l r hr (rm.trans dm) (fun e => a (e ▸ rm)) (fun e => b (e ▸ rm)) with ep|eq
    · subst r
      exact dvd_mul_of_dvd_left (P.pow_dvd_card_of_pow_dvd_card (d.trans dm)) _
    · subst r
      exact dvd_mul_of_dvd_right (Q.pow_dvd_card_of_pow_dvd_card (d.trans dm)) _
  have le := Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos) dvd
  rcases le_total (Nat.card (P : Subgroup E)) (Nat.card (Q : Subgroup E)) with pq|qp
  · exact ⟨q,fq,Q,cq,by rw [pow_two]; exact le.trans (Nat.mul_le_mul_right _ pq)⟩
  exact ⟨p,fp,P,cp,by rw [pow_two]; exact le.trans (Nat.mul_le_mul_left _ qp)⟩


/-- The quotient costs r entries. If the kernel has at most two prime
divisors beyond 2 and 3, the additional index fits a single Sylow lift. -/
lemma fewStep [Finite E] (N : Subgroup E) [N.Normal] (few : Few (Nat.card N))
    (P : Sylow 2 E) (Q : Sylow 3 E) {r : ℕ} (v : Fin r → E ⧸ N)
    (wt : Weight (E ⧸ N) (2^r))
    (gen : Spans (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N)) v) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  let q := QuotientGroup.mk' N
  choose f hf using fun i => QuotientGroup.mk'_surjective N (v i)
  let H := (P : Subgroup E) ⊔ (Q : Subgroup E) ⊔ closure (Set.range f)
  have ph : (P : Subgroup E) ≤ H := le_sup_left.trans le_sup_left
  have qh : (Q : Subgroup E) ≤ H := le_sup_right.trans le_sup_left
  have full : H.map q = ⊤ := gen _ (map_mono ph) (map_mono qh)
    (fun i => ⟨f i,mem_sup_right (subset_closure (Set.mem_range_self i)),hf i⟩)
  obtain ⟨a,b⟩ := avoid P Q ph qh
  obtain ⟨p,hp,U,cp,le⟩ := dominates few (indexDiv N H full) a b
  obtain ⟨k,w,c,h⟩ := complete H a b
  have pay : 2^k ≤ Nat.card (U : Subgroup N) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm k,pow_mul]
    exact c.trans le
  refine ⟨k+r,Fin.append w f,?_,?_⟩
  · obtain ⟨B,s,e,hB⟩ := sylowLift cp N U wt
    rw [pow_add]
    exact ⟨B,s,e,(Nat.mul_le_mul_right _ pay).trans hB⟩
  intro T pt qt xs
  apply h T _ (fun i => by simpa using xs (Fin.castAdd r i))
  refine sup_le (sup_le pt qt) ((closure_le _).mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact (Fin.append_right w f i) ▸ xs (Fin.natAdd k i)

theorem generateReduced (E : Type u) [Group E] [Finite E]
    (pairs : Few (Nat.card E) ∨ ExceptionalPairs.{u})
    (P : Sylow 2 E) (Q : Sylow 3 E) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  by_cases z : (⊤ : Subgroup E) = ⊥
  · exact generate E (.inl (Group.isSolvable_of_top_eq_bot E z)) P Q
  obtain ⟨N,⟨norm,ne⟩,mn⟩ := (Set.toFinite {N : Subgroup E | N.Normal ∧ N ≠ ⊥}).exists_minimal
    ⟨⊤,inferInstanceAs (⊤ : Subgroup E).Normal,z⟩
  have hn : Chief N := ⟨ne,fun _ a b c => mn ⟨a,b⟩ c⟩
  have lower : Few (Nat.card (E ⧸ N)) ∨ ExceptionalPairs.{u} :=
    pairs.imp_left (fewDvd (by rw [← N.index_eq_card]; exact N.index_dvd_card))
  have sur := QuotientGroup.mk'_surjective N
  obtain ⟨r,v,wt,g⟩ := generateReduced (E ⧸ N) lower (P.mapSurjective sur) (Q.mapSurjective sur)
  by_cases few : Few (Nat.card N)
  · exact fewStep N few P Q v wt g
  have exc := pairs.resolve_left (fun a => few (fewDvd N.card_subgroup_dvd_card a))
  apply stepWith N hn _ P Q v wt g
  intro S _ _ _ q hq
  by_cases sol : Group.IsSolvable S
  · exact solvablePair S
  apply exc S sol
  intro fs
  obtain ⟨t,eq⟩ := orderPeel S (fun K _ hk => detect N hn q hq K hk) ⊤ inferInstance
  rw [card_top] at eq
  exact few (eq.symm ▸ fewPower (n := t) fs)
termination_by Nat.card E
decreasing_by
  have h := N.one_lt_card_iff_ne_bot.mpr ne
  have lt := Nat.mul_lt_mul_of_pos_left h (Nat.card_pos (α := E ⧸ N))
  rwa [mul_one, ← N.card_eq_card_quotient_mul_card_subgroup] at lt

end PaperII.Power.Tower
