module

public import PaperII.Power.SquareTower

@[expose] public section

/-! A larger subexponential allowance. The parameter a is uniform across all groups
and section passage uses real subquotients, not all divisors. -/
noncomputable section
namespace PaperII.Power.Flex
open Tower Finset Subgroup
open scoped Classical
universe u
variable {a b c n m : ℕ} {E S : Type u} [Group E] [Group S]

def root (b : ℕ) := Nat.findGreatest (fun s => (450*s)^4 ≤ b) b
def width (a b : ℕ) := b + a*2^(root b)
def cost (a b : ℕ) := width a b * b

lemma root_spec (b : ℕ) : (450*root b)^4 ≤ b :=
  Nat.findGreatest_spec (P := fun s => (450*s)^4 ≤ b) (Nat.zero_le b) (by simp)

lemma width_mono (a : ℕ) (l : b ≤ c) : width a b ≤ width a c :=
  Nat.add_le_add l (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide)
    (Nat.findGreatest_mono (P := fun s => (450*s)^4 ≤ b) (fun _ h => h.trans l) l)))

lemma square_le_cost (a b : ℕ) : sqCost b ≤ cost a b :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

lemma merge {t : ℕ} (a b c : ℕ) : cost a b*t + cost a c ≤ cost a (b*t+c) := by
  unfold cost
  rw [mul_assoc,mul_add (width a (b*t+c))]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (width_mono a (Nat.le_add_left _ _)))
  by_cases z : t = 0
  · simp [z]
  exact Nat.mul_le_mul_right _ (width_mono a
    ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)).trans (Nat.le_add_right _ _)))

def Sparse (a n : ℕ) : Prop :=
  ∃ q ∈ support6 n, (support6 n).card ≤ width a (Nat.log 2 (q ^ n.factorization q))

lemma small_support (non : (support6 n).Nonempty) (h : (support6 n).card ≤ a) :
    Sparse a n := by
  obtain ⟨q,hq⟩ := non
  exact ⟨q,hq,h.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_left _ _))⟩

lemma sparse_cost (hn : n ≠ 0) (h : Sparse a n) : Arithmetic (cost a) n := by
  obtain ⟨q,hq,hcard⟩ := h
  obtain ⟨l,hl,maxL⟩ := exists_max_image (support6 n) (fun p => p ^ n.factorization p) ⟨q,hq⟩
  obtain ⟨lp,ld,lg,lc⟩ := info6 hl
  let U := l ^ n.factorization l
  let b := Nat.log 2 U
  have lu : l ≤ U := by
    have h : 1 ≤ n.factorization l :=
      (lp.pow_dvd_iff_le_factorization hn).mp (by rwa [pow_one])
    simpa using Nat.pow_le_pow_right lp.pos h
  have b2 : 2 ≤ b := Nat.le_log_of_pow_le (by decide) (lg.trans lu)
  have lim : (support6 n).card ≤ width a b :=
    hcard.trans (width_mono a (Nat.log_mono_right (maxL q hq)))
  have up : 0 < U := lt_of_lt_of_le lp.pos lu
  refine ⟨l,n.factorization l,b,l,lp,lc,Nat.ordProj_dvd n l,
    Nat.pow_log_le_self 2 up.ne',lp,ld,?_⟩
  intro m k dm h2 h3 pk
  have m0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn dm
  have sub := support_of_index dm hn h2 h3
  have small : m ≤ U^(width a b) := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization m0
      _ ≤ ∏ _p ∈ m.primeFactors, U := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
          ((Nat.factorization_le_iff_dvd m0 hn).mpr dm p)).trans (maxL p (sub hp))
      _ ≤ U^(width a b) := by
        rw [Finset.prod_const]
        exact Nat.pow_le_pow_right up ((card_le_card sub).trans lim)
  have below : 2^(2*k) ≤ 2^((b+b)*width a b) := by
    rw [pow_mul,pow_mul]
    have hu : U ≤ 2^(b+b) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
      (Nat.pow_le_pow_right (by decide) (show b+1 ≤ b+b by omega))
    exact ((Nat.pow_le_pow_left lg k).trans (pk.size.trans small)).trans
      (Nat.pow_le_pow_left hu _)
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp below
  change k ≤ width a b * b
  rw [add_mul,mul_comm b] at e
  omega

/-- Explicit numerical certificates using the largest jump prime. -/
lemma count_cost {p l e : ℕ} (pr : l.Prime) (cp : l.Coprime 6) (dv : l^e ∣ n)
    (hb : 2^b ≤ l^e) (pp : p.Prime) (pd : p ∣ n)
    (cap : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p)
    (count : ∀ d : ℕ, d ∣ n → (¬2 ∣ d) → (¬3 ∣ d) →
      d.primeFactorsList.length + d.factorization p ≤ 2 * cost a b) :
    Arithmetic (cost a) n := by
  refine ⟨l,e,b,p,pr,cp,dv,hb,pp,pd,?_⟩
  intro m k dm h2 h3 pk
  have d := (pk.count pp.one_lt (fun q hq dq => cap q hq (dq.trans dm))).trans (count m dm h2 h3)
  omega

def IsSection (E S : Type u) [Group E] [Group S] :=
  ∃ I : Subgroup E, ∃ f : I →* S, Function.Surjective f

lemma IsSection.sub (J : Subgroup E) (h : IsSection J S) : IsSection E S := by
  obtain ⟨K,f,hf⟩ := h
  let eqv := MulEquiv.ofBijective (J.subtype.subgroupMap K)
    ⟨J.subtype.subgroupMap_injective K J.subtype_injective,J.subtype.subgroupMap_surjective K⟩
  exact ⟨K.map J.subtype,f.comp eqv.symm.toMonoidHom,hf.comp eqv.symm.surjective⟩

lemma IsSection.sur {D : Type u} [Group D] {g : E →* D} (hg : Function.Surjective g)
    (h : IsSection D S) : IsSection E S := by
  obtain ⟨K,f,hf⟩ := h
  exact ⟨K.comap g,f.comp (g.subgroupComap K),hf.comp (g.subgroupComap_surjective K hg)⟩

lemma IsSection.dvd [Finite E] (h : IsSection E S) : Nat.card S ∣ Nat.card E := by
  obtain ⟨K,f,hf⟩ := h
  exact (Subgroup.card_dvd_of_surjective hf).trans K.card_subgroup_dvd_card

def Hard (a : ℕ) (S : Type u) [Group S] : Prop :=
  ¬ Group.IsSolvable S ∧ 3 < (support6 (Nat.card S)).card ∧
  ¬ Sparse a (Nat.card S) ∧ ¬ Arithmetic (cost a) (Nat.card S)

def Rest (a : ℕ) : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], Hard a S → Funded (cost a) S

def Local (a : ℕ) (E : Type u) [Group E] : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    IsSection E S → Hard a S → Funded (cost a) S

lemma rest_of_remaining (a : ℕ) (h : Tower.Remaining.{u}) : Rest.{u} a := by
  intro S _ _ _ bad
  have no : ¬ Arithmetic sqCost (Nat.card S) := by
    rintro ⟨l,e,v,p,pr,cp,d,bnd,pp,pd,t⟩
    exact bad.2.2.2 ⟨l,e,v,p,pr,cp,d,bnd,pp,pd,fun m k dm a2 a3 g =>
      (t m k dm a2 a3 g).trans (square_le_cost a v)⟩
  have mx := mt (supported Nat.card_pos.ne' (Finset.card_pos.mp (by have := bad.2.1; omega))) no
  obtain ⟨l,e,b,pr,cp,d,bnd,t⟩ := h S bad.1 bad.2.1
    (fun q hq => lt_of_not_ge (fun l => mx (.inr ⟨q,hq,l⟩))) no
  refine ⟨l,e,b,pr,cp,d,bnd,?_⟩
  intro H h2 h3
  obtain ⟨k,w,hk,gen⟩ := t H h2 h3
  exact ⟨k,w,hk.trans (square_le_cost a b),gen⟩

theorem fund [Finite E] [IsSimpleGroup E] (h : Hard a E → Funded (cost a) E)
    (non : (support6 (Nat.card E)).Nonempty) : Funded (cost a) E := by
  by_cases sol : Group.IsSolvable E
  · obtain ⟨l,e,b,pr,cp,d,bnd,t⟩ := fundPair (solvablePair E) non
    refine ⟨l,e,b,pr,cp,d,bnd,?_⟩
    intro H h2 h3
    obtain ⟨k,w,hk,gen⟩ := t H h2 h3
    exact ⟨k,w,hk.trans (square_le_cost a b),gen⟩
  by_cases ok : Arithmetic (cost a) (Nat.card E)
  · exact arithmeticFunds ok
  refine h ⟨sol,lt_of_not_ge ?_,fun sp => ok (sparse_cost Nat.card_pos.ne' sp),ok⟩
  intro sm
  obtain ⟨l,e,b,p,pr,cp,d,bnd,pp,pd,t⟩ := supported Nat.card_pos.ne' non (.inl sm)
  exact ok ⟨l,e,b,p,pr,cp,d,bnd,pp,pd,fun m k dm a2 a3 g =>
    (t m k dm a2 a3 g).trans (square_le_cost a b)⟩

end PaperII.Power.Flex
