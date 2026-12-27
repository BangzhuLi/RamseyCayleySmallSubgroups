module

public import PaperII.Power.SectionCost

@[expose] public section

noncomputable section
namespace PaperII.Power.Flex
open Tower Subgroup Finset
open scoped Classical
universe u
variable {E : Type u} [Group E] [Finite E] {a : ℕ}

def Built (a : ℕ) (P Q : Subgroup E) :=
  ∃ (b k : ℕ) (w : Fin k → E), Weight E (2^b) ∧ k ≤ cost a b ∧ Spans P Q w

lemma step (N : Subgroup E) [N.Normal] (hn : Chief N)
    (h : Local a E) (P : Sylow 2 E) (Q : Sylow 3 E)
    (gen : Built a (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N))) :
    Built a (P : Subgroup E) Q := by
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
  obtain ⟨prime,e,b,ap,cp,div,bound,rel⟩ := fund (h S ⟨N,z,hz⟩) non
  have fa : Fact prime.Prime := ⟨ap⟩
  let U : Sylow prime N := Classical.arbitrary _
  have hi := restrictIndex H N
  obtain ⟨h2,h3⟩ := avoid P Q ph qh
  obtain ⟨t,k,w,c,ke,gw⟩ := relativePeel rel cover (H.subgroupOf N)
    (fun d => h2 (d.trans hi)) (fun d => h3 (d.trans hi)) ⊤ inferInstance
  rw [card_top] at c
  have earn : 2^(b*t) ≤ Nat.card (U : Subgroup N) := by
    have dd : prime^(e*t) ∣ Nat.card N := by rw [c,pow_mul]; exact pow_dvd_pow_of_dvd div _
    rw [pow_mul]
    apply (Nat.pow_le_pow_left bound t).trans
    rw [← pow_mul]
    exact Nat.le_of_dvd Nat.card_pos (U.pow_dvd_card_of_pow_dvd_card dd)
  refine ⟨b*t+r,k+l,Fin.append (fun i => (w i : E)) f,?_,?_,?_⟩
  · obtain ⟨B,s,cs,hB⟩ := sylowLift cp N U wt
    rw [pow_add]
    exact ⟨B,s,cs,(Nat.mul_le_mul_right _ earn).trans hB⟩
  · exact (Nat.add_le_add ke sz).trans (merge a b r)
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

theorem generateLocal (E : Type u) [Group E] [Finite E]
    (h : Local a E) (P : Sylow 2 E) (Q : Sylow 3 E) :
    Built a (P : Subgroup E) Q := by
  by_cases z : (⊤ : Subgroup E) = ⊥
  · refine ⟨0,0,Fin.elim0,⟨⊥,inferInstance,?_,?_⟩,Nat.zero_le _,
      fun _ _ _ _ => top_unique (z.le.trans bot_le)⟩
    · rw [card_bot]; decide
    · rw [card_bot,pow_zero]
  obtain ⟨N,⟨norm,ne⟩,mn⟩ := (Set.toFinite {N : Subgroup E | N.Normal ∧ N ≠ ⊥}).exists_minimal
    ⟨⊤,inferInstanceAs (⊤ : Subgroup E).Normal,z⟩
  have hn : Chief N := ⟨ne,fun _ a b c => mn ⟨a,b⟩ c⟩
  have sur := QuotientGroup.mk'_surjective N
  have lower : Local a (E ⧸ N) := fun S _ _ _ v => h S (IsSection.sur sur v)
  exact step N hn h P Q (generateLocal (E ⧸ N) lower
    (P.mapSurjective sur) (Q.mapSurjective sur))
termination_by Nat.card E
decreasing_by
  have h := N.one_lt_card_iff_ne_bot.mpr ne
  have lt := Nat.mul_lt_mul_of_pos_left h (Nat.card_pos (α := E ⧸ N))
  rwa [mul_one, ← N.card_eq_card_quotient_mul_card_subgroup] at lt

end PaperII.Power.Flex
