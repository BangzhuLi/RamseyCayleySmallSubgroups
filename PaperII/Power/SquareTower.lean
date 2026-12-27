module

public import PaperII.Power.PrimeBudget

@[expose] public section

/-! Quadratic allowance on the logarithm of a *single* soluble witness. -/
noncomputable section
open Subgroup Group Finset
open scoped Classical
namespace PaperII.Power.Tower
universe u
variable {E : Type u} [Group E] [Finite E]

/-- Only simple sections outside the numerical test still need a
relative rank bound. The order restriction makes the input local. -/
def Residue (n : ℕ) : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    Nat.card S ∣ n → ¬ Group.IsSolvable S →
    3 < (support6 (Nat.card S)).card →
    (∀ q ∈ support6 (Nat.card S),
      Nat.log 2 (q^(Nat.card S).factorization q) + 1 < (support6 (Nat.card S)).card) →
    ¬ Arithmetic sqCost (Nat.card S) → Funded sqCost S

def Remaining : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ Group.IsSolvable S →
    3 < (support6 (Nat.card S)).card →
    (∀ q ∈ support6 (Nat.card S),
      Nat.log 2 (q^(Nat.card S).factorization q) + 1 < (support6 (Nat.card S)).card) →
    ¬ Arithmetic sqCost (Nat.card S) → Funded sqCost S

lemma Remaining.localize (h : Remaining.{u}) (n : ℕ) : Residue.{u} n :=
  fun S _ _ _ _ => h S

lemma residueDvd {m n : ℕ} (h : Residue.{u} n) (d : m ∣ n) : Residue.{u} m :=
  fun S _ _ _ e => h S (e.trans d)

lemma residueThree {n : ℕ} (hn : n ≠ 0) (h : (support6 n).card ≤ 3) : Residue.{u} n :=
  fun _ _ _ _ d _ l => (l.not_ge ((card_le_card (support_dvd d hn)).trans h)).elim

omit [Finite E] in
lemma fundPair (ex : ∃ a b : E, closure {a,b} = ⊤) (non : (support6 (Nat.card E)).Nonempty) :
    Funded sqCost E := by
  obtain ⟨p,hp⟩ := non
  obtain ⟨prime,d,l,c⟩ := info6 hp
  obtain ⟨x,y,g⟩ := ex
  refine ⟨p,1,2,prime,c,by rwa [pow_one],by rw [pow_one]; exact l,?_⟩
  intro H _ _
  refine ⟨2,Fin.cons x (Fin.cons y Fin.elim0),by decide,?_⟩
  intro T _ ht
  exact pairTest x y g T (ht 0) (ht 1)

theorem exceptionalImpliesRemaining (pairs : ExceptionalPairs.{u}) : Remaining.{u} := by
  intro S _ _ _ ns big _ _
  apply fundPair
  · apply pairs S ns
    rintro ⟨p,q,_,_,_,_,f⟩
    have sub : support6 (Nat.card S) ⊆ {p,q} := by
      intro l hl
      obtain ⟨h,a,b⟩ := mem_filter.mp hl
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
      simpa using f l pr d a b
    have t := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_singleton] at t
    omega
  exact card_pos.mp (by omega)

lemma fundImage [IsSimpleGroup E] {n : ℕ} (h : Residue.{u} n) (d : Nat.card E ∣ n)
    (non : (support6 (Nat.card E)).Nonempty) : Funded sqCost E := by
  by_cases sol : Group.IsSolvable E
  · exact fundPair (solvablePair E) non
  by_cases a : Arithmetic sqCost (Nat.card E)
  · exact arithmeticFunds a
  have bad := mt (supported Nat.card_pos.ne' non) a
  apply h E d sol (lt_of_not_ge (fun l => bad (.inl l))) _ a
  exact fun p hp => lt_of_not_ge (fun e => bad (.inr ⟨p,hp,e⟩))

def Built (P Q : Subgroup E) :=
  ∃ (b k : ℕ) (w : Fin k → E), Weight E (2^b) ∧ k ≤ sqCost b ∧ Spans P Q w

lemma squareStep (N : Subgroup E) [N.Normal] (hn : Chief N)
    (h : Residue.{u} (Nat.card E)) (P : Sylow 2 E) (Q : Sylow 3 E)
    (gen : Built (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N))) :
    Built (P : Subgroup E) Q := by
  obtain ⟨r,l,v,wt,sz,g⟩ := gen
  let q := QuotientGroup.mk' N
  choose f hf using fun i => QuotientGroup.mk'_surjective N (v i)
  let H := (P : Subgroup E) ⊔ (Q : Subgroup E) ⊔ closure (Set.range f)
  have ph : (P : Subgroup E) ≤ H := le_sup_left.trans le_sup_left
  have qh : (Q : Subgroup E) ≤ H := le_sup_right.trans le_sup_left
  have full : H.map q = ⊤ := g _ (map_mono ph) (map_mono qh)
    (fun i => ⟨f i,mem_sup_right (subset_closure (Set.mem_range_self i)),hf i⟩)
  have sub (T : Subgroup E) (pt : (P : Subgroup E) ≤ T) (qt : (Q : Subgroup E) ≤ T)
      (st : ∀ i, f i ∈ T) : H ≤ T :=
    sup_le (sup_le pt qt) ((closure_le _).mpr (by rintro _ ⟨i,rfl⟩; exact st i))
  by_cases done : H = ⊤
  · exact ⟨r,l,f,liftWeight q (QuotientGroup.mk'_surjective N) wt,sz,
      fun T pt qt st => top_unique (done.ge.trans (sub T pt qt st))⟩
  have nt : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hn.1
  obtain ⟨S,gs,fs,ss,z,hz⟩ := simpleImage N
  have cover := fun (K : Subgroup N) (_ : K.Normal) (hk : K ≠ ⊥) => detect N hn z hz K hk
  obtain ⟨p,pp,pd,pl,_⟩ := outside P Q H ph qh done
  have non : (support6 (Nat.card S)).Nonempty := by
    obtain ⟨t,c⟩ := orderPeel S cover ⊤ inferInstance
    rw [card_top] at c
    have nd := pd.trans (indexDiv N H full)
    rw [c] at nd
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,pp.dvd_of_dvd_pow nd,Nat.card_pos.ne'⟩,by omega,by omega⟩⟩
  obtain ⟨a,e,b,ap,cp,div,bound,rel⟩ := fundImage h
    ((Subgroup.card_dvd_of_surjective hz).trans N.card_subgroup_dvd_card) non
  have fa : Fact a.Prime := ⟨ap⟩
  let U : Sylow a N := Classical.arbitrary _
  have hi := restrictIndex H N
  obtain ⟨h2,h3⟩ := avoid P Q ph qh
  obtain ⟨t,k,w,c,ke,gw⟩ := relativePeel rel cover (H.subgroupOf N)
    (fun d => h2 (d.trans hi)) (fun d => h3 (d.trans hi)) ⊤ inferInstance
  rw [card_top] at c
  have cost : 2^(b*t) ≤ Nat.card (U : Subgroup N) := by
    have dd : a^(e*t) ∣ Nat.card N := by rw [c,pow_mul]; exact pow_dvd_pow_of_dvd div _
    rw [pow_mul]
    apply (Nat.pow_le_pow_left bound t).trans
    rw [← pow_mul]
    exact Nat.le_of_dvd Nat.card_pos (U.pow_dvd_card_of_pow_dvd_card dd)
  refine ⟨b*t+r,k+l,Fin.append (fun i => (w i : E)) f,?_,?_,?_⟩
  · obtain ⟨B,s,cs,hB⟩ := sylowLift cp N U wt
    rw [pow_add]
    exact ⟨B,s,cs,(Nat.mul_le_mul_right _ cost).trans hB⟩
  · unfold sqCost at ke sz ⊢
    have tt : t ≤ t*t := by nlinarith
    apply (Nat.add_le_add (ke.trans (Nat.mul_le_mul_left (b*b) tt)) sz).trans
    exact (show b*b*(t*t) + r*r ≤ (b*t+r)*(b*t+r) by nlinarith [Nat.zero_le (b*t*r)])
  intro T pt qt xs
  have ht := sub T pt qt (fun i => by simpa using xs (Fin.natAdd k i))
  have kn : N ≤ T := by
    have ns := gw (T.subgroupOf N) (fun _ hy => ht hy) (fun i => by
      change (w i : E) ∈ T
      simpa using xs (Fin.castAdd l i))
    exact fun x hx => ns (mem_top (⟨x,hx⟩ : N))
  have im : T.map q = ⊤ := top_unique (full.ge.trans (map_mono ht))
  have ker : q.ker ≤ T := (QuotientGroup.ker_mk' N).le.trans kn
  exact (Subgroup.comap_map_eq_self ker).symm.trans
    ((congrArg (Subgroup.comap q) im).trans (Subgroup.comap_top q))

theorem squareGenerate (E : Type u) [Group E] [Finite E]
    (h : Residue.{u} (Nat.card E)) (P : Sylow 2 E) (Q : Sylow 3 E) :
    Built (P : Subgroup E) Q := by
  by_cases z : (⊤ : Subgroup E) = ⊥
  · obtain ⟨k,w,hk,g⟩ := generate E (.inl (Group.isSolvable_of_top_eq_bot E z)) P Q
    exact ⟨k,k,w,hk,by unfold sqCost; nlinarith,g⟩
  obtain ⟨N,⟨norm,ne⟩,mn⟩ := (Set.toFinite {N : Subgroup E | N.Normal ∧ N ≠ ⊥}).exists_minimal
    ⟨⊤,inferInstanceAs (⊤ : Subgroup E).Normal,z⟩
  have hn : Chief N := ⟨ne,fun _ a b c => mn ⟨a,b⟩ c⟩
  have lower := residueDvd h (show Nat.card (E ⧸ N) ∣ Nat.card E by
    rw [← N.index_eq_card]; exact N.index_dvd_card)
  have sur := QuotientGroup.mk'_surjective N
  exact squareStep N hn h P Q (squareGenerate (E ⧸ N) lower
    (P.mapSurjective sur) (Q.mapSurjective sur))
termination_by Nat.card E
decreasing_by
  have h := N.one_lt_card_iff_ne_bot.mpr ne
  have lt := Nat.mul_lt_mul_of_pos_left h (Nat.card_pos (α := E ⧸ N))
  rwa [mul_one, ← N.card_eq_card_quotient_mul_card_subgroup] at lt

end PaperII.Power.Tower
