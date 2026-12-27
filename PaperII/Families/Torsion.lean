module

public import PaperII.Families.Count

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup
universe u

theorem rank_cyclic_quotient {G : Type u} [CommGroup G] [Finite G] (x : G) :
    Group.rank G ≤ Group.rank (G ⧸ zpowers x) + 1 := by
  classical
  let q := QuotientGroup.mk' (zpowers x)
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective (zpowers x)).hasRightInverse
  obtain ⟨S,hS,hT⟩ := Group.rank_spec (G ⧸ zpowers x)
  let T := insert x (S.image s)
  have hk : q.ker ≤ closure (T : Set G) := by
    rw [show q.ker = zpowers x from QuotientGroup.ker_mk' _]
    exact zpowers_le.mpr (subset_closure (Finset.mem_insert_self _ _))
  have hm : (closure (T : Set G)).map q = ⊤ := by
    rw [MonoidHom.map_closure]
    refine top_unique (hT.symm.le.trans (closure_mono ?_))
    intro y hy
    exact ⟨s y,Finset.mem_insert_of_mem (Finset.mem_image_of_mem s hy),hs y⟩
  have hg : closure (T : Set G) = ⊤ := by
    rw [← comap_map_eq_self hk,hm,comap_top]
  exact (Group.rank_le hg).trans ((Finset.card_insert_le x (S.image s)).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans_eq hS)))

abbrev pPowers (G : Type u) [CommGroup G] (p : ℕ) : Subgroup G :=
  (powMonoidHom (α := G) p).range

theorem drop_prime {G : Type u} [CommGroup G] [Finite G] (x : G)
    (hx : orderOf x = Monoid.exponent G) {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ Monoid.exponent G) :
    p * Nat.card ((G ⧸ zpowers x) ⧸ pPowers (G ⧸ zpowers x) p) ≤
      Nat.card (G ⧸ pPowers G p) := by
  let Q := G ⧸ zpowers x
  let q := QuotientGroup.mk' (zpowers x)
  let f := (QuotientGroup.mk' (pPowers Q p)).comp q
  have he : pPowers G p ≤ f.ker := by
    rintro _ ⟨y,rfl⟩
    change QuotientGroup.mk' (pPowers Q p) (q (y^p)) = 1
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨q y,rfl⟩
  let F := QuotientGroup.lift (pPowers G p) f he
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (pPowers Q p) y
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (zpowers x) w
    exact ⟨QuotientGroup.mk' (pPowers G p) z,rfl⟩
  let a := QuotientGroup.mk' (pPowers G p) x
  have ha : a ∈ F.ker := by
    change QuotientGroup.mk' (pPowers Q p) (q x) = 1
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr (mem_zpowers _),map_one]
  have hn : a ≠ 1 := by
    intro h
    obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff x (N := pPowers G p)).mp h
    change y^p = x at hy
    have hm := Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G))
    have hu := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    apply (Nat.div_lt_self hm hp.one_lt).not_ge
    apply le_trans hx.ge
    apply orderOf_le_of_pow_eq_one hu
    rw [← hy, ← pow_mul, Nat.mul_div_cancel' hd, Monoid.pow_exponent_eq_one]
  let _ : Fact p.Prime := ⟨hp⟩
  have ho : orderOf a = p := by
    apply orderOf_eq_prime _ hn
    unfold a
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  have hk := Nat.le_of_dvd Nat.card_pos (F.ker.orderOf_dvd_natCard ha)
  rw [ho] at hk
  have hc := card_ker_mul_card_range F
  rw [MonoidHom.range_eq_top.mpr surj,card_top] at hc
  exact (Nat.mul_le_mul_right _ hk).trans_eq hc

theorem prime_attains (G : Type u) [CommGroup G] [Finite G] [Nontrivial G] :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ Monoid.exponent G ∧
      Nat.card (powMonoidHom (α := G) p).ker = p ^ Group.rank G := by
  classical
  induction hn : Nat.card G using Nat.strongRecOn generalizing G with
  | ind n ih =>
    obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
    let Q := G ⧸ zpowers x
    have hm := Monoid.one_lt_exponent (G := G)
    have hlt : Nat.card Q < n := by
      rw [← hn,card_eq_card_quotient_mul_card_subgroup (zpowers x),Nat.card_zpowers,hx]
      simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left hm (Nat.card_pos (α := Q)))
    obtain ⟨p,hp,hd,he⟩ : ∃ p : ℕ, Nat.Prime p ∧ p ∣ Monoid.exponent G ∧
        p ^ Group.rank Q ≤ Nat.card (Q ⧸ pPowers Q p) := by
      cases subsingleton_or_nontrivial Q with
      | inl h =>
        obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
        exact ⟨p,hp,hd,by rw [Group.rank_eq_zero Q,pow_zero]; exact Nat.card_pos⟩
      | inr h =>
        obtain ⟨p,hp,hd,he⟩ := ih _ hlt Q rfl
        rw [power_kernel] at he
        exact ⟨p,hp,hd.trans (Group.exponent_quotient_dvd _),he.ge⟩
    refine ⟨p,hp,hd,le_antisymm (torsion_bound G hp.pos) ?_⟩
    rw [power_kernel]
    apply (Nat.pow_le_pow_right hp.pos (rank_cyclic_quotient x)).trans
    rw [pow_succ']
    exact (Nat.mul_le_mul_left p he).trans (drop_prime x hx hp hd)

end PaperII.Families
