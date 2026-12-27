module

public import PaperII.Power.RelativePeel

@[expose] public section

noncomputable section
open Subgroup Group Finset
open scoped Classical
namespace PaperII.Power.Tower
universe u
variable {E : Type u} [Group E] [Finite E] {p n m k : ℕ}

/-- A one-step prime index can only use a prime at least p. All
other steps cost at least two prime factors with multiplicity. -/
lemma Packs.count (hp : 1 < p) (pk : Packs p m k)
    (cap : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) :
    2*k ≤ m.primeFactorsList.length + m.factorization p := by
  induction pk with
  | nil => simp
  | @more d m k hd h ih =>
    have dm : 1 < d := hp.trans_le hd
    have mpos : 0 < m := lt_of_lt_of_le (pow_pos (by omega : 0 < p) _) h.size
    have dp : d ≠ 0 := by omega
    have aux : 2 ≤ d.primeFactorsList.length + d.factorization p := by
      have prod := Nat.prod_primeFactorsList dp
      cases he : d.primeFactorsList with
      | nil => rw [he,List.prod_nil] at prod; omega
      | cons a t =>
        cases t with
        | cons b l => simp only [List.length_cons]; omega
        | nil =>
          have prime : a.Prime := Nat.prime_of_mem_primeFactorsList (n := d) (by simp [he])
          have ad : a = d := by simpa [he] using prod
          have eq := le_antisymm (cap a prime (ad.symm ▸ dvd_mul_right d m : a ∣ d*m))
            (hd.trans ad.ge)
          have e : d = p := ad.symm.trans eq
          rw [e,← eq,prime.factorization_self]
          simp
    have add := (Nat.perm_primeFactorsList_mul dp mpos.ne').length_eq
    rw [List.length_append] at add
    have l := ih (fun q hq d => cap q hq (dvd_mul_of_dvd_right d _))
    rw [add,Nat.factorization_mul dp mpos.ne',Finsupp.add_apply]
    omega

def support6 (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3)

lemma support_dvd (d : m ∣ n) (hn : n ≠ 0) : support6 m ⊆ support6 n :=
  filter_subset_filter _ (Nat.primeFactors_mono d hn)

lemma support_of_index (d : m ∣ n) (hn : n ≠ 0) (a : ¬2 ∣ m) (b : ¬3 ∣ m) :
    m.primeFactors ⊆ support6 n := by
  intro p h
  have hp := (Nat.mem_primeFactors.mp h).2.1
  exact mem_filter.mpr ⟨Nat.primeFactors_mono d hn h,
    fun e => a (e ▸ hp),fun e => b (e ▸ hp)⟩

lemma info6 (h : p ∈ support6 n) : p.Prime ∧ p ∣ n ∧ 4 ≤ p ∧ p.Coprime 6 := by
  obtain ⟨ph,e,f⟩ := mem_filter.mp h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp ph
  have := hp.two_le
  refine ⟨hp,d,by omega,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro bad
  rcases hp.dvd_mul.mp (show p ∣ 2*3 from bad) with h|h
  · exact e ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  · exact f ((Nat.prime_three.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)

/-- The earning prime l and the jump prime p can be unrelated. -/
def Arithmetic (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ l a b p : ℕ, l.Prime ∧ l.Coprime 6 ∧ l^a ∣ n ∧ 2^b ≤ l^a ∧
    p.Prime ∧ p ∣ n ∧
    ∀ m k : ℕ, m ∣ n → (¬2 ∣ m) → (¬3 ∣ m) → Packs p m k → k ≤ f b

def Funded (f : ℕ → ℕ) (E : Type u) [Group E] : Prop :=
  ∃ l a b : ℕ, l.Prime ∧ l.Coprime 6 ∧ l^a ∣ Nat.card E ∧
    2^b ≤ l^a ∧ Relative E (f b)

lemma arithmeticFunds [IsSimpleGroup E] {f : ℕ → ℕ} (h : Arithmetic f (Nat.card E)) :
    Funded f E := by
  obtain ⟨l,a,b,p,hl,cp,d,size,hp,pd,pay⟩ := h
  have fact : Fact p.Prime := ⟨hp⟩
  refine ⟨l,a,b,hl,cp,d,size,?_⟩
  intro H h2 h3
  have ch : Chief (⊤ : Subgroup E) := ⟨top_ne_bot,fun K _ ne _ =>
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left ne).ge⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := (⊤ : Subgroup E)) p
    (by rwa [card_top])
  obtain ⟨k,w,c,_,g⟩ := chiefComplete ⊤ ch x hx H (sup_top_eq H)
  exact ⟨k,w,pay H.index k H.index_dvd_card h2 h3 c,g⟩

def sqCost (b : ℕ) := b*b

lemma supported (hn : n ≠ 0) (non : (support6 n).Nonempty)
    (lim : (support6 n).card ≤ 3 ∨ ∃ q ∈ support6 n,
      (support6 n).card ≤ Nat.log 2 (q ^ n.factorization q) + 1) :
    Arithmetic sqCost n := by
  obtain ⟨l,hl,maxL⟩ := exists_max_image (support6 n) (fun p => p ^ n.factorization p) non
  obtain ⟨lp,ld,lg,lc⟩ := info6 hl
  let U := l ^ n.factorization l
  let b := Nat.log 2 U
  have lu : l ≤ U := by
    have h : 1 ≤ n.factorization l :=
      (lp.pow_dvd_iff_le_factorization hn).mp (by rwa [pow_one])
    simpa using Nat.pow_le_pow_right lp.pos h
  have b2 : 2 ≤ b := Nat.le_log_of_pow_le (by decide) (lg.trans lu)
  have width : (support6 n).card ≤ b+1 := by
    rcases lim with h|⟨q,hq,e⟩
    · omega
    exact e.trans (Nat.succ_le_succ (Nat.log_mono_right (maxL q hq)))
  have up : 0 < U := lt_of_lt_of_le lp.pos lu
  refine ⟨l,n.factorization l,b,l,lp,lc,Nat.ordProj_dvd n l,
    Nat.pow_log_le_self 2 up.ne',lp,ld,?_⟩
  intro m k dm h2 h3 pk
  have m0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn dm
  have sub := support_of_index dm hn h2 h3
  have small : m ≤ U^(b+1) := by
    calc
      _ = ∏ q ∈ m.primeFactors, q ^ m.factorization q := Nat.prod_primeFactors_pow_factorization m0
      _ ≤ ∏ _q ∈ m.primeFactors, U := by
        apply Finset.prod_le_prod
        intro q hq
        exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos
          ((Nat.factorization_le_iff_dvd m0 hn).mpr dm q)).trans (maxL q (sub hq))
      _ ≤ U^(b+1) := by
        rw [Finset.prod_const]
        exact Nat.pow_le_pow_right up ((card_le_card sub).trans width)
  have below : 2^(2*k) < 2^((b+1)*(b+1)) := by
    rw [pow_mul,pow_mul]
    exact ((Nat.pow_le_pow_left lg k).trans (pk.size.trans small)).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U) (by omega))
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp below
  unfold sqCost
  nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega), Nat.zero_le ((b-1)*(b-1))]

end PaperII.Power.Tower
