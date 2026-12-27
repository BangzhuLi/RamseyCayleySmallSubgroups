module

public import PaperII.Families.Kernels

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Finset

def targetM (r : ℕ) := r*Nat.log 2 r / 32

theorem slice_params (p r : ℕ) (hp : p.Prime) (hr : 2^64 ≤ r) :
    r ≤ targetM r ∧ 0 < Nat.clog p (targetM r) ∧ 8 * Nat.clog p (targetM r) ≤ r := by
  let t := Nat.log 2 r
  have ht : 64 ≤ t := Nat.le_log_of_pow_le (by decide) hr
  have hl : t < r := Nat.log_lt_self 2 (by omega)
  have hb : r ≤ targetM r := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    (Nat.mul_le_mul_left _ (show 32 ≤ t by omega))
  refine ⟨hb,Nat.clog_pos hp.one_lt (by omega),?_⟩
  have h1 : Nat.clog p (targetM r) ≤ (t+1)*2 := by
    rw [Nat.clog_le_iff_le_pow hp.one_lt,pow_mul,pow_two]
    have h2 : r ≤ p^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le.trans
      (Nat.pow_le_pow_left hp.two_le _)
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul h2 (hl.le.trans h2))
  have h3 : (t+1)^2 ≤ 4*r := (square_step _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  nlinarith

theorem layer_budget {p r k s a : ℕ} (hp : p.Prime) (hr : 2^64 ≤ r)
    (hk : k = Nat.clog p (targetM r)) (hs : k+s = r) (ha : 1 ≤ a) (hak : a ≤ k) :
    k * (p^(k*a+s*(k-a)) * 2^min (p^a) (2*targetM r)) ≤ p^(s*k) := by
  obtain ⟨h0,h1,h2⟩ := slice_params p r hp hr
  have hk' : 0 < k := hk.symm ▸ h1
  have hm : 2*targetM r ≤ r/4 * Nat.log 2 r := by
    have hh := Nat.mul_div_le (r*Nat.log 2 r) 32
    unfold targetM
    nlinarith [Nat.mul_le_mul_right (Nat.log 2 r) (show r ≤ 16*(r/4) by omega)]
  have hcap := shared_cap hp.two_le hk ha hak
  have hex : k * min (p^a) (2*targetM r) ≤ Nat.log 2 r * (a*(r/4)) := by
    nlinarith [Nat.mul_le_mul_left a hm]
  have h3 : 2^min (p^a) (2*targetM r) ≤ p^(a*(r/4)) := by
    apply (Nat.pow_le_pow_iff_left hk'.ne').mp
    rw [← pow_mul, Nat.mul_comm _ k, ← pow_mul, Nat.mul_comm _ k]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hex).trans
    rw [pow_mul,pow_mul p k]
    exact Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (show r ≠ 0 by omega)).trans
      (h0.trans (hk.symm ▸ Nat.le_pow_clog hp.one_lt (targetM r)))) _
  apply (Nat.mul_le_mul (Nat.lt_pow_self hp.one_lt (n := k)).le
    (Nat.mul_le_mul_left _ h3)).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right hp.pos
  have hv : 2*k + r/4 ≤ s := by omega
  nlinarith [Nat.mul_le_mul_left a hv, Nat.mul_le_mul_left k ha,
    Nat.mul_sub_left_distrib s k a, Nat.mul_le_mul_left s hak,
    congrArg (s * ·) (Nat.sub_add_cancel hak)]

variable {p k s r : ℕ} [Fact p.Prime] {X Y : Type}
    [CommGroup X] [CommGroup Y] [Finite X] [Finite Y] [Fintype (X →* Y)]

theorem graph_budget (hx : Nat.card X = p^k) (hy : Nat.card Y = p^s)
    (hi : Fintype.card (X →* Y) = p^(s*k)) (hr : 2^64 ≤ r)
    (hk : k = Nat.clog p (targetM r)) (hs : k+s = r)
    (f : X →* Y) (C : (X →* Y) → ℕ)
    (caps : ∀ g, C g < Nat.card (f/g).ker ∧ C g ≤ 2*targetM r) :
    ∑ g, 2^(C g) ≤ 2 * Fintype.card (X →* Y) := by
  classical
  have hp := (Fact.out : Nat.Prime p)
  have hX : IsPGroup p X := IsPGroup.iff_card.mpr ⟨k,hx⟩
  choose d hd using fun g : X →* Y => IsPGroup.iff_card.mp (hX.to_subgroup (f/g).ker)
  have hd' (g) : d g ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    ((hd g).ge.trans ((f/g).ker.card_le_card_group.trans_eq hx))
  let T (a : ℕ) := univ.filter (fun g => d g = a)
  let E (a : ℕ) := ∑ g ∈ T a, 2^(C g)
  have sumE : ∑ a ∈ range (k+1), E a = ∑ g, 2^(C g) :=
    sum_fiberwise_of_maps_to (g := d) (fun g _ => mem_range.mpr (Nat.lt_succ_of_le (hd' g))) _
  have hz : E 0 ≤ Fintype.card (X →* Y) := by
    have he (g) (h : g ∈ T 0) : 2^(C g) = (1:ℕ) := by
      have hh := (caps g).1
      rw [hd,(mem_filter.mp h).2,pow_zero] at hh
      rw [show C g = 0 by omega,pow_zero]
    unfold E
    rw [sum_congr rfl he]
    simpa using card_le_univ (T 0)
  have layer (a : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) : k * E a ≤ Fintype.card (X →* Y) := by
    have ht : (T a).card ≤ p^(k*a+s*(k-a)) := by
      have hc := kernel_count hx hy f hak
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
      apply le_trans _ hc
      exact card_le_card fun g hg => mem_filter.mpr
        ⟨mem_univ _,(hd g).trans (congrArg (p ^ ·) (mem_filter.mp hg).2)⟩
    have hb : E a ≤ (T a).card * 2^min (p^a) (2*targetM r) := by
      apply le_trans _ (show ∑ _ ∈ T a, 2^min (p^a) (2*targetM r) =
          (T a).card * 2^min (p^a) (2*targetM r) by simp).le
      apply sum_le_sum
      intro g hg
      apply Nat.pow_le_pow_right (by decide)
      refine le_min ?_ (caps g).2
      have hh := (caps g).1
      rw [hd,(mem_filter.mp hg).2] at hh
      exact hh.le
    rw [hi]
    exact (Nat.mul_le_mul_left k (hb.trans (Nat.mul_le_mul_right _ ht))).trans
      (layer_budget hp hr hk hs ha hak)
  rw [← sumE,sum_range_succ',two_mul]
  apply Nat.add_le_add _ hz
  have hpos : 0 < k := hk.symm ▸ (slice_params p r hp hr).2.1
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [mul_sum]
  simpa using sum_le_sum (s := range k) (fun i hi => layer (i+1) (Nat.succ_pos _) (mem_range.mp hi))

end PaperII.Families
