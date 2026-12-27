module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Prime descent counts actual subgroups without classifying finite abelian groups. -/
set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup
universe u

def small (G : Type u) [Group G] (l : ℕ) :=
  Nat.card {H : Subgroup G // Nat.card H ≤ l}

theorem power_kernel (G : Type u) [CommGroup G] [Finite G] (p : ℕ) :
    Nat.card (powMonoidHom (α := G) p).ker =
    Nat.card (G ⧸ (powMonoidHom (α := G) p).range) := by
  let f : G →* G := powMonoidHom p
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    ((card_ker_mul_card_range f).trans (card_eq_card_quotient_mul_card_subgroup f.range))

theorem torsion_bound (G : Type u) [CommGroup G] [Finite G] {p : ℕ} (hp : 0 < p) :
    Nat.card (powMonoidHom (α := G) p).ker ≤ p ^ Group.rank G := by
  rw [power_kernel]
  let f : G →* G := powMonoidHom p
  have h (x : G ⧸ f.range) : x ^ p = 1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective f.range x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y,rfl⟩
  exact (Nat.le_of_dvd (pow_pos hp _) (card_dvd_exponent_pow_rank' _ h)).trans
    (Nat.pow_le_pow_right hp
      (Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective f.range)))

theorem sigma_bound {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, Finite (B i)]
    {n : ℕ} (h : ∀ i, Nat.card (B i) ≤ n) :
    Nat.card (Sigma B) ≤ Nat.card ι * n := by
  let _ := Fintype.ofFinite ι
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

theorem exact_count (h : ℕ) (hh : 0 < h) (G : Type u) [CommGroup G] [Finite G] :
    Nat.card {H : Subgroup G // Nat.card H = h} ≤ h ^ Group.rank G := by
  classical
  induction h using Nat.strongRecOn generalizing G with
  | ind h ih =>
    by_cases h1 : h = 1
    · subst h
      simp
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    let _ : Fact p.Prime := ⟨hp⟩
    let X := (powMonoidHom (α := G) p).ker
    let T := {H : Subgroup G // Nat.card H = h}
    let P (x : X) := zpowers (x.val)
    let q (x : X) := QuotientGroup.mk' (P x)
    let B (x : X) := {K : Subgroup (G ⧸ P x) // Nat.card K = h / p}
    have step (H : T) : ∃ x : X, (q x).ker ≤ H.val ∧ Nat.card (H.val.map (q x)) = h / p := by
      let _ := Fintype.ofFinite H.val
      obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := H.val) p
        (by rw [← Nat.card_eq_fintype_card, H.2]; exact hd)
      have ho : orderOf (y.val) = p := (orderOf_coe y).trans hy
      let x : X := ⟨y.val, by
        change y.val ^ p = 1
        rw [← ho, pow_orderOf_eq_one]⟩
      have hk : (q x).ker = P x := QuotientGroup.ker_mk' _
      have hl : (q x).ker ≤ H.val := by rw [hk]; exact zpowers_le.mpr y.property
      refine ⟨x,hl,?_⟩
      have hc := relIndex_mul_card (q x).ker H.val
      rw [relIndex_ker, inf_eq_left.mpr hl, hk, H.2] at hc
      have hx : Nat.card (P x) = p := (Nat.card_zpowers _).trans ho
      rw [hx] at hc
      exact Nat.eq_of_mul_eq_mul_right hp.pos (hc.trans (Nat.div_mul_cancel hd).symm)
    choose a ha hb using step
    let code : T → Sigma B := fun H => ⟨a H,H.val.map (q (a H)),hb H⟩
    let decode : Sigma B → Subgroup G := fun c => c.2.val.comap (q c.1)
    have left (H : T) : decode (code H) = H.val := comap_map_eq_self (ha H)
    have hi : Function.Injective code := by
      intro H K e
      exact Subtype.ext ((left H).symm.trans ((congrArg decode e).trans (left K)))
    have hpos := Nat.div_pos (Nat.le_of_dvd hh hd) hp.pos
    have sub (x : X) : Nat.card (B x) ≤ (h / p) ^ Group.rank G :=
      (ih (h/p) (Nat.div_lt_self hh hp.one_lt) hpos (G ⧸ P x)).trans
        (Nat.pow_le_pow_right hpos (Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective _)))
    apply (Nat.card_le_card_of_injective code hi).trans
    apply (sigma_bound sub).trans
    apply (Nat.mul_le_mul_right _ (torsion_bound G hp.pos)).trans
    rw [← mul_pow, Nat.mul_div_cancel' hd]

theorem abelian_small (G : Type u) [CommGroup G] [Finite G] (l : ℕ) :
    small G l ≤ l ^ (Group.rank G + 1) := by
  classical
  let T := {H : Subgroup G // Nat.card H ≤ l}
  let B (i : Fin l) := {H : Subgroup G // Nat.card H = i.val + 1}
  have coding (H : T) : ∃ i : Fin l, Nat.card H.val = i.val + 1 := by
    have := H.property
    have hp : 0 < Nat.card H.val := Nat.card_pos
    exact ⟨⟨Nat.card H.val - 1,by omega⟩,by dsimp; omega⟩
  choose a ha using coding
  let code : T → Sigma B := fun H => ⟨a H,H.val,ha H⟩
  have hi : Function.Injective code :=
    fun _ _ e => Subtype.ext (congrArg (fun b : Sigma B => b.snd.val) e)
  have sub (i : Fin l) : Nat.card (B i) ≤ l ^ Group.rank G :=
    (exact_count _ (Nat.succ_pos i.val) G).trans (Nat.pow_le_pow_left i.isLt _)
  apply (Nat.card_le_card_of_injective code hi).trans
  simpa [pow_succ'] using sigma_bound sub
end PaperII.Families
