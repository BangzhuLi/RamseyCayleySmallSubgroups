module

public import PaperII.Power.Assembly

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperII.Power
variable {G : Type*} [Group G]

theorem grow_le {H K : Subgroup G} {k : ℕ} (f : Fin k → G) :
    grow H k f ≤ K ↔ H ≤ K ∧ ∀ i, f i ∈ K := by
  induction k generalizing H with
  | zero => simp [grow]
  | succ k h =>
    rw [grow,h]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨le_sup_left.trans a,Fin.cases (a (Subgroup.mem_sup_right
        (Subgroup.mem_closure_singleton_self _))) b⟩
    · rintro ⟨a,b⟩
      exact ⟨within a (b 0),fun i => b i.succ⟩

theorem grow_pad {r t : ℕ} (f : Fin r → G) (h : r ≤ t) :
    ∃ g : Fin t → G, grow ⊥ t g = grow ⊥ r f := by
  induction t,h using Nat.le_induction with
  | base => exact ⟨f,rfl⟩
  | succ t h ih =>
    obtain ⟨g,e⟩ := ih
    refine ⟨Fin.cons 1 g,?_⟩
    have a : adjoin (⊥ : Subgroup G) 1 = ⊥ := le_antisymm
      (within le_rfl (Subgroup.one_mem _)) bot_le
    rw [grow,Fin.cons_zero,a]; simpa only [Fin.cons_succ] using e

def commutesWith (a : G) : Subgroup G where
  carrier := {x | Commute a x}
  one_mem' := Commute.one_right _
  mul_mem' := fun hx hy => Commute.mul_right hx hy
  inv_mem' := fun hx => Commute.inv_right hx

/-- K normal in H and its centralizer in H is contained in K. -/
def Controls (K H : Subgroup G) :=
  K ≤ H ∧ (∀ x ∈ H, ∀ y ∈ K, x*y*x⁻¹ ∈ K) ∧
    ∀ x ∈ H, (∀ y ∈ K, Commute x y) → x ∈ K

variable [Fintype G]

theorem control_bound {K H : Subgroup G} (h : Controls K H) {k : ℕ}
    (size : Nat.card K ≤ 2^k) : Nat.card H ≤ 2^(k*(k+1)) := by
  obtain ⟨f,hf⟩ := tail_code k (bot_le : (⊥ : Subgroup G) ≤ K) (by simpa using size)
  have hmem := ((grow_le f).mp hf.le).2
  let act (x : H) (i : Fin k) : K := ⟨_,h.2.1 _ x.property _ (hmem i)⟩
  have kernel (x y : H) (e : act x = act y) : (x:G)⁻¹*(y:G) ∈ K := by
    apply h.2.2 _ (H.mul_mem (H.inv_mem x.property) y.property)
    have incl : K ≤ commutesWith ((x:G)⁻¹*(y:G)) := by
      rw [← hf,grow_le]
      refine ⟨bot_le,?_⟩
      intro i
      have a : (x:G)*f i*(x:G)⁻¹ = (y:G)*f i*(y:G)⁻¹ := congrArg Subtype.val (congrFun e i)
      change (x:G)⁻¹*(y:G)*f i = f i*((x:G)⁻¹*(y:G))
      calc
        _ = (x:G)⁻¹*((y:G)*f i*(y:G)⁻¹)*(y:G) := by group
        _ = _ := by rw [← a]; group
    exact fun _ hy => incl hy
  have ex (a : Fin k → K) : ∃ x : H, (∃ y : H, act y = a) → act x = a := by
    by_cases b : ∃ y : H, act y = a
    · obtain ⟨y,hy⟩ := b
      exact ⟨y,fun _ => hy⟩
    · exact ⟨1,fun t => (b t).elim⟩
  choose rep hr using ex
  let code (x : H) : (Fin k → K) × K :=
    (act x, ⟨_,kernel (rep (act x)) x (hr _ ⟨x,rfl⟩)⟩)
  have inj : Function.Injective code := by
    intro x y e
    have ea : act x = act y := congrArg Prod.fst e
    have eb : (rep (act x):G)⁻¹*(x:G) = (rep (act y):G)⁻¹*(y:G) :=
      congrArg (fun p => (p.2:G)) e
    rw [ea] at eb
    exact Subtype.ext (mul_left_cancel eb)
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,← pow_succ,pow_mul]
  exact Nat.pow_le_pow_left size _

def unitCost : ℕ := 225^4 * 16^4

lemma fourth_growth (l : ℕ) : (l+1)^4 ≤ 16^4 * 2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    by_cases h : l+2 ≤ 16
    · exact (Nat.pow_le_pow_left h 4).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have e : 16*(l+2) ≤ 17*(l+1) := by omega
    have p := Nat.pow_le_pow_left e 4
    rw [mul_pow,mul_pow] at p
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^4)
    apply p.trans
    apply (Nat.mul_le_mul_left _ ih).trans
    have hh := Nat.mul_le_mul_right (16^4 * 2^l) (by decide : 17^4 ≤ 16^4 * 2)
    rw [pow_succ 2 l]
    exact hh.trans (le_of_eq (by ring))

lemma small_exponent (j : ℕ) (hj : 0 < j) :
    let k := 224*(Nat.log 2 j + 1)
    k*(k+1)*(k*(k+1)+1) ≤ unitCost*j := by
  let l := Nat.log 2 j
  let k := 224*(l+1)
  have h : k+1 ≤ 225*(l+1) := by unfold k; omega
  have h' : k*(k+1)+1 ≤ (225*(l+1))^2 :=
    (show k*(k+1)+1 ≤ (k+1)^2 by nlinarith).trans (Nat.pow_le_pow_left h _)
  calc
    k*(k+1)*(k*(k+1)+1) ≤ (225*(l+1))^2 * (225*(l+1))^2 :=
      Nat.mul_le_mul ((Nat.le_succ _).trans h') h'
    _ = 225^4 * (l+1)^4 := by ring
    _ ≤ 225^4*(16^4*2^l) := Nat.mul_le_mul_left _ (fourth_growth l)
    _ ≤ unitCost*j := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hj.ne')

lemma density_log (j : ℕ) : (densityLoss j)^4 ≤ 2^(224*(Nat.log 2 j + 1)) := by
  let l := Nat.log 2 j + 1
  have e : j ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1<2) j).le
  calc
    _ ≤ (2^12 * ((2^l)^2)^22)^4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left e _) _)) _
    _ = 2^((12+l*2*22)*4) := by rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← mul_assoc l]
    _ ≤ 2^(224*l) := Nat.pow_le_pow_right (by decide) (by unfold l; omega)

theorem tower_size {A F J : Subgroup G} {j : ℕ} (hj : 0 < j)
    (ha : Nat.card A ≤ (densityLoss j)^4) (haf : Controls A F) (hfj : Controls F J) :
    Nat.card J ≤ 2^(unitCost*j) :=
  (control_bound hfj (control_bound haf (ha.trans (density_log j)))).trans
    (Nat.pow_le_pow_right (by decide) (small_exponent j hj))

end PaperII.Power
