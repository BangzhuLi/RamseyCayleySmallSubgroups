module

public import PaperII.Power.BudgetTables
public import PaperII.Power.Alternative

@[expose] public section

/-! The numerical part of §2.6, including short witnesses, both deterministic
refinements and the large-layer enumeration. No colouring experiment is used. -/
noncomputable section
open Finset
namespace PaperII.Power
universe v
namespace Coding
variable {G : Type v} [Group G] [Fintype G]
variable {n K B A a d c b u j : ℕ} {z l : ℕ → ℕ}

structure Ready (n K B A a d c b u : ℕ) : Prop where
  big : 2 ≤ n
  cut : 32*(B+2*deg 2) ≤ K
  up : 1 ≤ u
  reachable : u ≤ width n
  mid : ∀ j ≥ u, 32*(2*deg A+2*(5+width j)) ≤ j
  group : 192*u*rate A B b*width c ≤ c
  labels : 1024*deg A*width n^3 ≤ n
  shortBill : 32*deg A*short n*width n ≤ n
  overhead : ∀ j ≤ boundary K n, 32*pad A a d n j ≤ n

theorem ready_eventually (hK : 32*(B+2*deg 2) ≤ K) (hu : 1 ≤ u)
    (hm : ∀ j ≥ u, 32*(2*deg A+2*(5+width j)) ≤ j)
    (hc : 192*u*rate A B b*width c ≤ c) (a d : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, Ready n K B A a d c b u := by
  obtain ⟨P,hP⟩ := polylog (1024*deg A) 3
  obtain ⟨Q,hQ⟩ := short_cost (32*deg A)
  obtain ⟨R,hR⟩ := pad_eventually A K a d
  have pos := Nat.two_pow_pos u
  refine ⟨2+2^u+P+Q+R,fun n hn => ⟨by omega,hK,hu,?_,hm,hc,hP n (by omega),
    hQ n (by omega),hR n (by omega)⟩⟩
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^u ≤ n)).trans (Nat.le_succ _)

theorem small (r : Ready n K B A a d c b u)
    (s : Scaled (Fintype.card G) (sigma G) n c)
    (h : SeedBounds (Fintype.card G) n K B A a d z l)
    (hj : j ∈ Icc 1 n) (hs : j ≤ boundary K n) (hn : 0 < n) (hp : 0 < j) :
    bill n u j (short n) (capSize (z j) j)
      (recordCount G (bits (Fintype.card G) (sigma G) c j) b j * l j *
        expense (Fintype.card G) j) hn hp ≤ price n u j := by
  obtain ⟨hz,hl⟩ := h.small j hj hs
  have cap' := cap hz (mem_Icc.mp hj).2
  have base := small_table B b c s.Npos hp hl
  have g := group_cost r.up r.group s j
  have p := r.overhead j hs
  unfold bill
  split
  next lt =>
    unfold rawCost
    rw [ite_eq_left lt]
    apply pay (Nat.mul_le_mul base (fee_le cap' (short n)) |>.trans (le_of_eq (pow_add ..).symm))
    rw [ite_eq_left lt,one_mul] at g ⊢
    linarith only [g,p,r.shortBill]
  next ge =>
    dsimp only
    rw [mul_assoc _ _ (feeBound _ _)]
    have f := refine_le cap' hn hp
    apply pay ((Nat.mul_le_mul base f).trans (le_of_eq (pow_add ..).symm))
    rw [ite_eq_right ge] at g ⊢
    have q := refinement_le (r.mid j (le_of_not_gt ge)) r.labels
    linarith only [g,p,q,Nat.le_mul_of_pos_left n hp]

theorem large (r : Ready n K B A a d c b u)
    (s : Scaled (Fintype.card G) (sigma G) n c)
    (h : SeedBounds (Fintype.card G) n K B A a d z l)
    (hj : j ∈ Icc 1 n) (hs : boundary K n < j) :
    rawCost n u j (short n) (capSize (z j) j) (l j * expense (Fintype.card G) j) ≤
      price n u j := by
  obtain ⟨hz,hl⟩ := h.large j hj hs
  have hp := (mem_Icc.mp hj).1
  have hk : 1 ≤ K := by have := r.cut; unfold deg at this; omega
  have w : width n ≤ j := (Nat.le_mul_of_pos_left _ hk).trans hs.le
  have ge := not_lt.mpr (r.reachable.trans w)
  have g := group_cost r.up r.group s j
  have f := large_table A b c (sigma G) (le_trans (by decide) s.Npos) hp w hl
  have z2 : z j ≤ n^2 := hz.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ r.big)
  have t := fee_le (cap z2 (mem_Icc.mp hj).2) n
  unfold rawCost
  rw [ite_eq_right ge]
  apply pay ((Nat.mul_le_mul f t).trans (le_of_eq (pow_add ..).symm))
  rw [ite_eq_right ge] at g ⊢
  have e := (Nat.mul_le_mul_right (width n) r.cut).trans hs.le
  linarith only [g,Nat.mul_le_mul_right n e]

def make (r : Ready n K B A a d c b u)
    (s : Scaled (Fintype.card G) (sigma G) n c)
    (h : SeedBounds (Fintype.card G) n K B A a d z l) :
    Budget G n u (short n) b (boundary K n) where
  k := bits (Fintype.card G) (sigma G) c
  z := z
  l := l
  fits j _ _ := fits s j
  small _ hj hs := small r s h hj hs
  large _ hj hs := large r s h hj hs

lemma enough (s : Scaled (Fintype.card G) (sigma G) n c) {M : ℕ}
    (h : 2^(6*M) ≤ Fintype.card G) : M ≤ n := by
  have t := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have r : 6*M ≤ units (Fintype.card G) (sigma G) :=
    t.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _))
  have u := r.trans ((Nat.le_mul_of_pos_left _ s.cpos).trans s.lower)
  omega
end Coding

open Coding

theorem descriptions_of_geometry (b : ℕ) (geo : GeometricInput.{v}) : Descriptions.{v} b := by
  obtain ⟨B,hB⟩ := geo
  let K := 32*(B+2*deg 2)
  have hk : 1 ≤ K := by unfold K deg; omega
  obtain ⟨A,a,d,n₀,hg⟩ := hB K hk
  obtain ⟨u,hu,hm⟩ := choose_u (deg A)
  obtain ⟨R,hR,hr⟩ := choose_c A B b u
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨R,h1,u,hu,fun C hC => ?_⟩
  have e : R ≤ ⌈C⌉₊ := by exact_mod_cast hC.trans (Nat.le_ceil C)
  obtain ⟨M,hM⟩ := ready_eventually (le_refl K) hu hm (hr _ e) a d
  refine ⟨2^(6*(M+n₀)),?_⟩
  intro G _ _ hG hN
  let n := ⌈C * scale G⌉₊
  have s := scaled hG (h1.trans hC)
  have en : M+n₀ ≤ n := enough s hN
  have r := hM n (by omega)
  obtain ⟨z,l,gm,limits⟩ := hg n (by omega) G hG
  obtain ⟨x,y,t⟩ := short_ok r.big
  exact ⟨short n,boundary K n,x,y,t,make r s limits,gm⟩

theorem unit_descriptions (geo : GeometricInput.{v}) : Descriptions.{v} unitCost :=
  descriptions_of_geometry unitCost geo

theorem simultaneous_prescriptions_of_geometry (g : TowerGeneration.{v}) (geo : GeometricInput.{v}) :
    SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_tower g (unit_descriptions geo)

theorem two_primes_of_geometry (g : TowerGeneration.{v}) (geo : GeometricInput.{v}) :
    TwoPrimes.{v} :=
  two_primes_of_tower g (unit_descriptions geo)

end PaperII.Power
