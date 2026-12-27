module

public import PaperII.Power.TowerFactors

@[expose] public section

noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

def Spans (P Q : Subgroup E) {n : ℕ} (w : Fin n → E) :=
  ∀ H : Subgroup E, P ≤ H → Q ≤ H → (∀ i, w i ∈ H) → H = ⊤

lemma indexDiv [Finite E] (N H : Subgroup E) [N.Normal]
    (full : H.map (QuotientGroup.mk' N) = ⊤) : H.index ∣ Nat.card N := by
  have hd := H.card_map_dvd (QuotientGroup.mk' N)
  rw [full,card_top] at hd
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α := E ⧸ N))
  have d := Nat.mul_dvd_mul_right hd H.index
  rwa [card_mul_index, N.card_eq_card_quotient_mul_card_subgroup] at d

lemma outside [Finite E] (P : Sylow 2 E) (Q : Sylow 3 E) (H : Subgroup E)
    (ph : (P : Subgroup E) ≤ H) (qh : (Q : Subgroup E) ≤ H) (nh : H ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ p ∣ H.index ∧ 4 ≤ p ∧ p.Coprime 6 := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp nh)
  have ne2 : p ≠ 2 := fun e => P.not_dvd_index (by have dp := d; rw [e] at dp; exact dp.trans (index_dvd_of_le ph))
  have ne3 : p ≠ 3 := fun e => Q.not_dvd_index (by have dp := d; rw [e] at dp; exact dp.trans (index_dvd_of_le qh))
  have gt := hp.two_le
  refine ⟨p,hp,d,by omega,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro bad
  rcases hp.dvd_mul.mp (show p ∣ 2*3 from bad) with h|h
  · exact ne2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  · exact ne3 ((Nat.prime_three.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)

/-- The index of the lifted generating subgroup tells us which prime to use.
When the lift already generates we need no new elements. -/
lemma stepWith [Finite E]
    (N : Subgroup E) [N.Normal] (hn : Chief N)
    (pairs : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (q : N →* S),
      Function.Surjective q → ∃ a b : S, closure {a,b} = ⊤)
    (P : Sylow 2 E) (Q : Sylow 3 E) {r : ℕ} (v : Fin r → E ⧸ N)
    (wt : Weight (E ⧸ N) (2^r))
    (gen : Spans (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N)) v) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  let q := QuotientGroup.mk' N
  have sur := QuotientGroup.mk'_surjective N
  choose f hf using fun i => sur (v i)
  have full (H : Subgroup E) (ph : (P : Subgroup E) ≤ H) (qh : (Q : Subgroup E) ≤ H)
      (fh : ∀ i, f i ∈ H) : H.map q = ⊤ :=
    gen _ (map_mono ph) (map_mono qh) (fun i => ⟨f i,fh i,hf i⟩)
  by_cases done : Spans P Q f
  · exact ⟨r,f,liftWeight q sur wt,done⟩
  unfold Spans at done
  push Not at done
  obtain ⟨H,ph,qh,fh,ne⟩ := done
  obtain ⟨p,hp,d,pl,cp⟩ := outside P Q H ph qh ne
  have fact : Fact p.Prime := ⟨hp⟩
  let U : Sylow p N := Classical.arbitrary _
  obtain ⟨k,w,hw,gw⟩ := chiefCostWith N hn pairs (d.trans (indexDiv N H (full H ph qh fh))) pl U
  refine ⟨k+r,Fin.append (fun i => (w i : E)) f,?_,?_⟩
  · obtain ⟨B,s,c,h⟩ := sylowLift cp N U wt
    rw [pow_add]
    exact ⟨B,s,c,(Nat.mul_le_mul_right _ hw).trans h⟩
  intro T pt qt xs
  have im := full T pt qt (fun i => by simpa using xs (Fin.natAdd k i))
  have sub : N ≤ T := by
    have a := gw (T.subgroupOf N) (fun i => by
      change (w i : E) ∈ T
      simpa using xs (Fin.castAdd r i))
    exact fun x hx => a.ge (mem_top (⟨x,hx⟩ : N))
  have ker : q.ker ≤ T := (QuotientGroup.ker_mk' N).le.trans sub
  exact (Subgroup.comap_map_eq_self ker).symm.trans
    ((congrArg (Subgroup.comap q) im).trans (Subgroup.comap_top q))

lemma step [Finite E] (pairs : Group.IsSolvable E ∨ PairGeneration.{u})
    (N : Subgroup E) [N.Normal] (hn : Chief N)
    (P : Sylow 2 E) (Q : Sylow 3 E) {r : ℕ} (v : Fin r → E ⧸ N)
    (wt : Weight (E ⧸ N) (2^r))
    (gen : Spans (P.map (QuotientGroup.mk' N)) (Q.map (QuotientGroup.mk' N)) v) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  apply stepWith N hn _ P Q v wt gen
  intro S _ _ _ q hq
  rcases pairs with sol|pair
  · have := Group.isSolvable_of_surjective hq
    exact solvablePair S
  exact pair S

theorem generate (E : Type u) [Group E] [Finite E]
    (pairs : Group.IsSolvable E ∨ PairGeneration.{u})
    (P : Sylow 2 E) (Q : Sylow 3 E) :
    ∃ (s : ℕ) (w : Fin s → E), Weight E (2^s) ∧ Spans P Q w := by
  by_cases z : (⊤ : Subgroup E) = ⊥
  · refine ⟨0,fun _ => 1,⟨⊥,inferInstance,?_,?_⟩,fun H _ _ _ => top_unique (z.le.trans bot_le)⟩
    · rw [card_bot]; decide
    · rw [card_bot,pow_zero]
  obtain ⟨N,⟨norm,ne⟩,mn⟩ := (Set.toFinite {N : Subgroup E | N.Normal ∧ N ≠ ⊥}).exists_minimal
    ⟨⊤,inferInstanceAs (⊤ : Subgroup E).Normal,z⟩
  have hn : Chief N := ⟨ne,fun _ a b c => mn ⟨a,b⟩ c⟩
  have lower : Group.IsSolvable (E ⧸ N) ∨ PairGeneration.{u} := by
    rcases pairs with h|h
    · exact Or.inl inferInstance
    exact Or.inr h
  have sur := QuotientGroup.mk'_surjective N
  obtain ⟨r,v,wt,g⟩ := generate (E ⧸ N) lower (P.mapSurjective sur) (Q.mapSurjective sur)
  exact step pairs N hn P Q v wt g
termination_by Nat.card E
decreasing_by
  have h := N.one_lt_card_iff_ne_bot.mpr ne
  have lt := Nat.mul_lt_mul_of_pos_left h (Nat.card_pos (α := E ⧸ N))
  rwa [mul_one, ← N.card_eq_card_quotient_mul_card_subgroup] at lt

end PaperII.Power.Tower
