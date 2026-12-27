module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
variable {G : Type*} [Group G]

def Active (g : G) : Prop := g ≠ 1 ∧ (orderOf g).Coprime 6

lemma odd2 {g : G} (h : Active g) : (orderOf g).Coprime 2 :=
  Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) h.2

lemma active_sq {g : G} (h : Active g) : Active (g ^ 2) := by
  have e := (odd2 h).orderOf_pow
  unfold Active
  rw [e]
  exact ⟨fun he => h.1 (orderOf_eq_one_iff.mp (e.symm.trans (orderOf_eq_one_iff.mpr he))),h.2⟩

lemma active_inv {g : G} (h : Active g) : Active g⁻¹ :=
  ⟨inv_ne_one.mpr h.1, by rw [orderOf_inv]; exact h.2⟩

lemma square_inj {x y : G} (hx : Active x) (hy : Active y)
    (h : x ^ 2 = y ^ 2) : x = y := by
  have ho : orderOf x = orderOf y := by
    rw [← (odd2 hx).orderOf_pow, h, (odd2 hy).orderOf_pow]
  let k := (orderOf x + 1) / 2
  have hk : 2 * k = orderOf x + 1 := by
    have hc := odd2 hx
    have hn : ¬ 2 ∣ orderOf x := fun he => by
      have := hc.symm.eq_one_of_dvd he
      contradiction
    unfold k
    omega
  have a := congrArg (fun g : G => g ^ k) h
  rw [← pow_mul, ← pow_mul, hk, pow_succ, pow_orderOf_eq_one, one_mul, ho,
    pow_succ, pow_orderOf_eq_one, one_mul] at a
  exact a

def orb (g : G) : Finset G := {g,g⁻¹}
def sq (v : Finset G) := v.image (fun g => g ^ 2)
def Live (v : Finset G) : Prop := ∃ g, Active g ∧ orb g = v

lemma orb_inv (g : G) : orb g⁻¹ = orb g := by ext; simp [orb,or_comm]
lemma orb_eq {g h : G} (e : orb g = orb h) : g = h ∨ g = h⁻¹ := by
  have : g ∈ orb h := e ▸ (show g ∈ orb g by simp [orb])
  simpa [orb] using this
lemma sq_orb (g : G) : sq (orb g) = orb (g^2) := by simp [sq,orb,inv_pow]
lemma sq_live {v : Finset G} (h : Live v) : Live (sq v) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,active_sq hg,(sq_orb g).symm⟩
lemma sq_ne {v : Finset G} (h : Live v) : sq v ≠ v := by
  obtain ⟨g,hg,rfl⟩ := h
  rw [sq_orb]
  intro e
  rcases orb_eq e with a | a
  · exact hg.1 (mul_left_cancel (show g*g = g*1 by simpa [pow_two] using a))
  · have b : g ^ 3 = 1 := by rw [pow_succ, a, inv_mul_cancel]
    exact hg.1 (orderOf_eq_one_iff.mp
      (hg.2.eq_one_of_dvd (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr b) (by decide : 3 ∣ 6))))
lemma sq_inj {v w : Finset G} (hv : Live v) (hw : Live w)
    (e : sq v = sq w) : v = w := by
  obtain ⟨g,hg,rfl⟩ := hv
  obtain ⟨k,hk,rfl⟩ := hw
  rw [sq_orb,sq_orb] at e
  rcases orb_eq e with a | a
  · rw [square_inj hg hk a]
  · rw [← inv_pow] at a
    rw [square_inj hg (active_inv hk) a, orb_inv]

/-- Orient each selected edge from v to sq v. Disjointness of the targets
follows from sq_inj, so it suffices to separate sources and targets. -/
def Packing (S : Finset (Finset G)) : Prop := ∀ v ∈ S, Live v ∧ sq v ∉ S
structure Matching (G : Type*) [Group G] where
  S : Finset (Finset G)
  valid : Packing S
  maximal : ∀ v, Live v → v ∉ S → ¬ Packing (insert v S)

variable [Fintype G]
theorem matching_exists (G : Type*) [Group G] [Fintype G] : Nonempty (Matching G) := by
  let A := univ.filter (Packing (G := G))
  have ne : A.Nonempty := ⟨∅, by simp [A,Packing]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image A Finset.card ne
  refine ⟨⟨S,(mem_filter.mp hS).2,?_⟩⟩
  intro v _ hn h
  have hh := hmax (insert v S) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [card_insert_of_notMem hn] at hh
  omega

variable (M : Matching G)

omit [Fintype G] in
theorem consecutive {v : Finset G} (hv : Live v) :
    v ∈ M.S ∨ sq v ∈ M.S ∨ sq (sq v) ∈ M.S := by
  by_contra! h
  apply M.maximal _ (sq_live hv) h.2.1
  intro w hw
  rcases mem_insert.mp hw with rfl | h'
  · exact ⟨sq_live hv,fun e => (mem_insert.mp e).elim (sq_ne (sq_live hv)) h.2.2⟩
  · obtain ⟨a,b⟩ := M.valid w h'
    exact ⟨a,fun e => (mem_insert.mp e).elim (fun eq => h.1 (sq_inj a hv eq ▸ h')) b⟩

def key (v : Finset G) := if v ∈ M.S then sq v else v
def coords : Finset (Finset G) := ((univ : Finset G).erase 1).image (fun g => key M (orb g))
abbrev Bits := ↥(coords M) → Bool
def bit (w : Bits M) (i : Finset G) := if h : i ∈ coords M then w ⟨i,h⟩ else false
def paint (w : Bits M) (v : Finset G) :=
  if v ∈ M.S then !(bit M w (key M v)) else bit M w (key M v)
def colour (w : Bits M) (g : G) := paint M w (orb g)
def Symm (c : G → Bool) := ∀ g, c g⁻¹ = c g
theorem symmetric (w : Bits M) : Symm (colour M w) := by
  intro g
  simp [colour,orb_inv]
lemma opposite (w : Bits M) {v : Finset G} (h : v ∈ M.S) :
    paint M w v ≠ paint M w (sq v) := by
  simp [paint,key,h,(M.valid v h).2]

def Restricted (c : G → Bool) := ∀ g, Active g →
  ¬ (c g = c (g^2) ∧ c (g^2) = c (g^4) ∧ c (g^4) = c (g^8))

theorem four_powers (w : Bits M) : Restricted (colour M w) := by
  intro g hg
  have a : sq (sq (orb g)) = orb (g^4) := by rw [sq_orb,sq_orb,← pow_mul]
  have b : sq (sq (sq (orb g))) = orb (g^8) := by rw [a,sq_orb,← pow_mul]
  unfold colour
  rw [← b, ← a, ← sq_orb g]
  rintro ⟨p,q,r⟩
  rcases consecutive M (v := orb g) ⟨_,hg,rfl⟩ with h | h | h
  · exact opposite M w h p
  · exact opposite M w h q
  · exact opposite M w h r
end PaperII.Power
