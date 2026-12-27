module

public import PaperII.Power.Structure
public import PaperII.Bridge

@[expose] public section

noncomputable section
open scoped Classical
open Finset Ramsey.Words Ramsey.Scales
namespace PaperII.Power.Geo

def coefficient (R : ℕ) := 5000*(R+1)

/-- Word-box choices, group-valued names including the root, and
finite tree choices. No factor counting I occurs here. -/
theorem small_cost {N n j r a d R : ℕ} (hN : 0 < N) (hj : 1 ≤ j)
    (hr : r ≤ R*j) (hs : a*width j^d ≤ R*j) :
    ((r+1)*(N*(n^2+1))^r) * (N^(names j (pieceLimit a d j)+1)*(n^16)^(pieceLimit a d j))
      ≤ smallLimit N n (coefficient R) a d j := by
  let s := pieceLimit a d j
  have hn : n < 2^width n := Nat.lt_pow_succ_log_self (by decide) n
  have hcap : n^2+1 ≤ 2^(2*width n) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left hn (by decide)
  have hrank : r+1 ≤ 2^(r*width n) :=
    (Nat.lt_two_pow_self (n := r)).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have ht : width s ≤ R*j+1 := by
    unfold s pieceLimit width
    rw [Nat.log_pow (by decide)]
    exact Nat.add_le_add_right hs 1
  have h1 : r + (names j s+1) ≤ coefficient R*j := by
    unfold names coefficient
    rw [mul_assoc,add_mul,one_mul]
    omega
  have h2 : r + 2*r + 16*s ≤ coefficient R*(1+s+j) := by
    have hR : R*j ≤ R*(1+s+j) := Nat.mul_le_mul_left _ (by omega)
    unfold coefficient
    rw [mul_assoc,add_mul,one_mul]
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul hrank (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left N hcap) r)) (Nat.mul_le_mul_left _ (time_cost n s))).trans ?_
  calc
    _ = N^(r+(names j s+1))*2^((r+2*r+16*s)*width n) := by
      rw [mul_pow,← pow_mul,show 2*width n*r = 2*r*width n by ring,
        add_mul (r+2*r),add_mul r (2*r),pow_add 2,pow_add 2,pow_add N]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hN h1)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h2))

/-- Public families for fixed j. The stronger target does not require
admissibility, disjointness or a lower bound on the cross differences. -/
def SmallAt (G : Type*) [Group G] [Fintype G] (n j z l : ℕ) : Prop :=
  ∃ F : Subgroup G → Finset (Finset G), (∀ I, (F I).card ≤ l) ∧
    ∀ X Y : Finset G, X.card = n → Y.card = n → (cross X Y).card ≤ j*n →
      ∃ I : Subgroup G, Nat.card I ≤ 256*n*j^30 ∧
        (cross (elems I) X).card ≤ densityLoss j * X.card ∧
        ∃ Z ∈ F I, Z.card ≤ z ∧ Seed X Y Z n

variable {G : Type*} [Group G] [Fintype G] {n j : ℕ}

def smallTable (n j s r : ℕ) (I : Subgroup G) :=
  (errorPool {I} r (n^2)).biUnion (table n j s)

theorem small_of_structure {a d R r w : ℕ} (hn : 128 ≤ n) (hj : j ∈ Icc 1 n)
    (hcap : 256*n*j^30 ≤ n^2) (hr : r ≤ R*j)
    (hs : a*width j^d ≤ R*j) (hw : 4*(j^2)^3*w ≤ pieceLimit a d j)
    (hstruct : StructureInput G (129*(j^2)^10) r w) :
    SmallAt G n j (n^coefficient R) (smallLimit (Fintype.card G) n (coefficient R) a d j) := by
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  let s := pieceLimit a d j
  have hD (I : Subgroup G) (D) (hd : D ∈ errorPool {I} r (n^2)) : D.card ≤ n^4 :=
    (errorPool_size hd).trans_eq (by ring)
  refine ⟨smallTable n j s r,?_,?_⟩
  · intro I
    have hc := errorPool_card ({I} : Finset (Subgroup G)) r (n^2)
    rw [card_singleton,one_mul] at hc
    exact (union_cost _ _ hc (fun D hd => table_cost (by omega) j s (hD I D hd))).trans
      (small_cost Fintype.card_pos hj hr hs)
  intro X Y hx hy hd
  obtain ⟨I,hi,hc,D,hmem,p,hs',hp⟩ :=
    structure_data hstruct (by omega) hj hx hy hd hcap
  obtain ⟨Z,hz,hsz,seed⟩ := table_hits hn hj hj' hx hy hd p (hs'.trans hw) hp
  refine ⟨I,hi,hc,Z,mem_biUnion.mpr ⟨D,hmem,hz⟩,hsz.trans ?_,seed⟩
  exact (Nat.mul_le_mul_right n (hD I D hmem)).trans ((pow_succ n 4).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by unfold coefficient; omega)))

theorem cap_eventual (K : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j ≤ boundary K n, 256*n*j^30 ≤ n^2 := by
  obtain ⟨n₀,h⟩ := polylog (K := 256*K^30) (D := 30)
  refine ⟨n₀,fun n hn j hj => ?_⟩
  have he : j ≤ K*tau n := hj.trans (Nat.mul_le_mul_left _ (by unfold width tau; omega))
  calc
    _ ≤ 256*n*(K*tau n)^30 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = (256*K^30*tau n^30)*n := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (h n hn)
end PaperII.Power.Geo
