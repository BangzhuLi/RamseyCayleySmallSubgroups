module

public import PaperII.Entropy.Growth

@[expose] public section

noncomputable section
open Real Subgroup
namespace PaperII.Entropy
variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

def finish (H : Subgroup G) (n : ℕ) :=
  ∃ (k : ℕ) (w : Fin k → G), k ≤ n ∧
    ∀ T : Subgroup G, H ≤ T → (∀ i, w i ∈ T) → T = ⊤

omit [Finite G] [IsSimpleGroup G] in
lemma finish.add {H : Subgroup G} {x : G} {n : ℕ}
    (done : finish (joinOne H x) n) : finish H (n+1) := by
  obtain ⟨k,w,e,f⟩ := done
  refine ⟨k+1,Fin.cons x w,Nat.succ_le_succ e,fun T ht st => f T ?_ ?_⟩
  · exact sup_le ht ((closure_le _).mpr (Set.singleton_subset_iff.mpr (by simpa using st 0)))
  · exact fun i => by simpa using st i.succ

omit [IsSimpleGroup G] in
lemma idx_big {H : Subgroup G} (h : H ≠ ⊤) : log 2 ≤ log H.index := by
  have ne : H.index ≠ 1 := mt index_eq_one.mp h
  have pos := H.index_pos
  exact log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ H.index by omega))

omit [IsSimpleGroup G] in
lemma card_big {H : Subgroup G} (h : H ≠ ⊥) : log 2 ≤ log (Nat.card H) := by
  have d : 2 ≤ Nat.card H := H.one_lt_card_iff_ne_bot.mpr h
  exact log_le_log (by norm_num) (by exact_mod_cast d)

lemma ratio_finish (n : ℕ) (H : Subgroup G) (ne : H ≠ ⊥)
    (lim : log H.index * log (Nat.card G) <
      (2:ℝ)^n * log (Nat.card H) * log 2) : finish H n := by
  induction n generalizing H with
  | zero =>
    have eq : H = ⊤ := by
      by_contra ht
      rw [pow_zero,one_mul,mul_comm _ (log 2)] at lim
      have ge : log (Nat.card H) ≤ log (Nat.card G) := by
        linarith only [split_log H,idx_nn H]
      exact lim.not_ge (mul_le_mul (idx_big ht) ge (card_nn H)
        (idx_nn H))
    exact ⟨0,Fin.elim0,le_rfl,fun _ u _ => top_unique (eq.ge.trans u)⟩
  | succ n ih =>
    obtain ⟨x,d⟩ := double_ratio H
    let J := joinOne H x
    have nj : J ≠ ⊥ := fun e => ne (bot_unique ((sub_join H x).trans e.le))
    apply finish.add (x := x)
    apply ih J nj
    have h₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
    have a := h₂.trans_le (card_big ne)
    have c := h₂.trans_le (card_big nj)
    have z := log_nonneg (by exact_mod_cast (Nat.card_pos (α := G)) : (1:ℝ) ≤ Nat.card G)
    rw [pow_succ] at lim
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * log (Nat.card H) by positivity)
    change 2 * log (Nat.card H) * log J.index ≤ log (Nat.card J) * log H.index at d
    calc
      _ = 2 * log (Nat.card H) * log J.index * log (Nat.card G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right d z
      _ = log (Nat.card J) * (log H.index * log (Nat.card G)) := by ring
      _ < _ := mul_lt_mul_of_pos_left lim c
      _ = _ := by ring

lemma small_finish (d : ℕ) (H : Subgroup G) (ne : H ≠ ⊥)
    (h : H.index < 2 ^ (2^d)) : finish H (2*d+1) := by
  apply ratio_finish _ _ ne
  have v := log_lt_log (show (0:ℝ) < H.index by exact_mod_cast H.index_pos)
    (show (H.index : ℝ) < (2:ℝ)^(2^d:ℕ) by exact_mod_cast h)
  rw [log_pow,Nat.cast_pow,Nat.cast_ofNat] at v
  have p : 0 < log (2:ℝ) := log_pos (by norm_num)
  have a := card_big ne
  have b : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have c : log (Nat.card G) ≤ (2:ℝ) * 2^d * log (Nat.card H) := by
    rw [← split_log H]
    nlinarith only [v,mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^d by positivity),
      mul_le_mul_of_nonneg_right b (p.trans_le a).le]
  have pos : 0 < log (Nat.card G) :=
    p.trans_le (a.trans ((le_add_of_nonneg_right (idx_nn H)).trans_eq (split_log H)))
  refine (mul_lt_mul_of_pos_right v pos).trans_le ?_
  refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (2:ℝ)^d * log 2)).trans_eq ?_
  rw [pow_succ,two_mul d,pow_add]
  ring

/-- Uniform for all starting subgroups, including the identity subgroup. -/
theorem relative (d : ℕ) (H : Subgroup G) (h : H.index < 2^(2^d)) :
    finish H (2*d+2) := by
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  have ne : joinOne H x ≠ ⊥ := fun e => hx (mem_bot.mp
    (e.le (show x ∈ joinOne H x from mem_sup_right (mem_closure_singleton_self x))))
  exact (small_finish d _ ne (lt_of_le_of_lt
    (Nat.le_of_dvd H.index_pos (index_dvd_of_le (sub_join H x))) h)).add

end PaperII.Entropy
