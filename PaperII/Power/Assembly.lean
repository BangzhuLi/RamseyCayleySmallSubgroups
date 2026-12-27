module

public import PaperII.Power.Recover

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power
universe v
variable {G : Type v} [Group G] [Fintype G] {n j u vtx : ℕ}

def Layer (X Y : Finset G) (n j : ℕ) :=
  X.card = n ∧ Y.card = n ∧ Disjoint X Y ∧ Admissible X ∧
    (j-1)*n < (cross X Y).card ∧ (cross X Y).card ≤ j*n

/-- The group hypotheses are stated separately from both geometric tasks. -/
def Generation : Prop :=
  ∀ (G : Type v) [Group G] [Fintype G], SplitAt G 2 ∧ SplitAt G 3

def densityLoss (j : ℕ) := 2^12 * (j^2)^22

def OddEstimate (b : ℕ) : Prop :=
  ∀ (G : Type v) [Group G] [Fintype G], ∀ j : ℕ, 0 < j →
    CoprimeBound G (densityLoss j) (b*j)

def rawCost (n u j vtx m l : ℕ) :=
  ((l * feeBound m (if j < u then vtx else n) : ℕ) : ℝ)

def price (n u j : ℕ) : ℝ :=
  2 ^ ((((if j < u then 1 else j : ℕ) * n : ℕ) : ℝ) / 8)

def bill (n u j vtx m l : ℕ) (hn : 0 < n) (hj : 0 < j) : ℝ :=
  if j < u then rawCost n u j vtx m l else
  let b := standard hn hj
  ((l * (countThin b m)^2 * feeBound b.a n : ℕ) : ℝ)

def recordCount (G : Type v) [Group G] [Fintype G] (k b j : ℕ) :=
  s G 2 * s G 3 * Fintype.card G ^ (2*(k+1)+b*j)

/-- Uniform numerical requirements, independent of any family of sets. -/
structure Budget (G : Type v) [Group G] [Fintype G] (n u vtx b cutoff : ℕ) where
  k : ℕ → ℕ
  z : ℕ → ℕ
  l : ℕ → ℕ
  fits : ∀ j ∈ Icc 1 n, j ≤ cutoff →
    ((256 * n * j^30 : ℕ) : ℝ) ≤ 2^(k j) * L G
  small : ∀ j ∈ Icc 1 n, j ≤ cutoff → ∀ hn : 0<n, ∀ hj : 0<j,
    bill n u j vtx (capSize (z j) j)
      (recordCount G (k j) b j * l j * expense (Fintype.card G) j) hn hj ≤ price n u j
  large : ∀ j ∈ Icc 1 n, cutoff < j →
    rawCost n u j vtx (capSize (z j) j) (l j * expense (Fintype.card G) j) ≤ price n u j

/-- Descriptions with and without a structural subgroup. The latter are used
only above the cutoff. All lists are independent of sample and matching. -/
structure Geometry (G : Type v) [Group G] [Fintype G] (n cutoff : ℕ) (z l : ℕ → ℕ) where
  small : ℕ → Subgroup G → Finset (Finset G)
  large : ℕ → Finset (Finset G)
  small_card : ∀ j ∈ Icc 1 n, j ≤ cutoff → ∀ I, (small j I).card ≤ l j
  large_card : ∀ j ∈ Icc 1 n, cutoff < j → (large j).card ≤ l j
  structured : ∀ j ∈ Icc 1 n, j ≤ cutoff → ∀ X Y : Finset G, Layer X Y n j →
    ∃ I : Subgroup G, Nat.card I ≤ 256*n*j^30 ∧
      (cross (elems I) X).card ≤ densityLoss j * X.card ∧
      ∃ Z ∈ small j I, Z.card ≤ z j ∧ Seed X Y Z n
  unstructured : ∀ j ∈ Icc 1 n, cutoff < j → ∀ X Y : Finset G, Layer X Y n j →
    ∃ Z ∈ large j, Z.card ≤ z j ∧ Seed X Y Z n

def Raw (G : Type v) [Group G] (n j z l : ℕ) :=
  ∃ A : Finset (Finset G), A.card ≤ l ∧ ∀ X Y : Finset G, Layer X Y n j →
    ∃ Z ∈ A, Z.card ≤ z ∧ Seed X Y Z n

def Cheap (G : Type v) [Group G] [Fintype G] (b j : ℕ) : Prop :=
  ∀ k, Nat.card {I : Subgroup G // Relevant I (densityLoss j) k} ≤ recordCount G k b j

theorem small_raw {b c : ℕ} (hc : Cheap G b j)
    (B : Budget G n u vtx b c) (A : Geometry G n c B.z B.l)
    (hj : j ∈ Icc 1 n) (hs : j ≤ c) :
    Raw G n j (B.z j) (recordCount G (B.k j) b j * B.l j) := by
  let R := {I : Subgroup G // Relevant I (densityLoss j) (B.k j)}
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let _ : Fintype R := Fintype.ofFinite R
  let F (I : R) := A.small j I.val
  have cardR : (univ : Finset R).card ≤ recordCount G (B.k j) b j := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact hc _
  refine ⟨univ.biUnion F,(card_biUnion_le_card_mul _ F (B.l j)
    (fun I _ => A.small_card _ hj hs I.val)).trans (Nat.mul_le_mul_right _ cardR),?_⟩
  intro X Y hy
  obtain ⟨I,hi,hd,Z,hz,hz',seed⟩ := A.structured j hj hs X Y hy
  have hn : 0 < n := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  have rel : Relevant I (densityLoss j) (B.k j) :=
    ⟨(Nat.cast_le.mpr hi).trans (B.fits j hj hs),X,card_pos.mp (hy.1.symm ▸ hn),hy.2.2.2.1,hd⟩
  exact ⟨Z,mem_biUnion.mpr ⟨⟨I,rel⟩,mem_univ _,hz⟩,hz',seed⟩

def HasFamily (G : Type v) [Group G] (n j u vtx : ℕ) :=
  ∃ F : Finset (CoverPair G),
    ((∑ p ∈ F, fee (if j < u then vtx else n) p : ℕ) : ℝ) ≤ price n u j ∧
    ∀ X Y : Finset G, Layer X Y n j → ∃ p ∈ F, X ⊆ p.1 ∧ Y ⊆ p.2

theorem from_raw {z l : ℕ} (R : Raw G n j z l) (hn : 0<n) (hj : 0<j)
    (cost : rawCost n u j vtx (capSize z j) (l*expense (Fintype.card G) j) ≤ price n u j ∨
      bill n u j vtx (capSize z j) (l*expense (Fintype.card G) j) hn hj ≤ price n u j) :
    HasFamily G n j u vtx := by
  obtain ⟨A,ha,cover⟩ := R
  let S := A.filter fun Z => Z.card ≤ z
  let F := S.biUnion (fun Z => both Z j)
  have sz : F.card ≤ l*expense (Fintype.card G) j :=
    (card_biUnion_le_card_mul _ _ _ (fun Z _ => both_cost Z j)).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ha))
  have cap (p) (hp : p ∈ F) : p.1.card ≤ capSize z j ∧ p.2.card ≤ capSize z j := by
    obtain ⟨Z,hz,ep⟩ := mem_biUnion.mp hp
    exact both_cap (mem_filter.mp hz).2 ep
  have inside (X Y : Finset G) (t : Layer X Y n j) : ∃ p ∈ F, X ⊆ p.1 ∧ Y ⊆ p.2 := by
    obtain ⟨Z,hz,h,seed⟩ := cover X Y t
    obtain ⟨p,ep,hp⟩ := both_covers hn t.1 t.2.1 t.2.2.2.2.2 seed
    exact ⟨p,mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨hz,h⟩,ep⟩,hp⟩
  have direct (p : rawCost n u j vtx (capSize z j) (l*expense (Fintype.card G) j) ≤ price n u j) :
      HasFamily G n j u vtx :=
    ⟨F,(Nat.cast_le.mpr (pay _ sz cap)).trans p,inside⟩
  rcases cost with a|a
  · exact direct a
  unfold bill at a
  split at a
  · exact direct a
  next ge =>
    let b := standard hn hj
    refine ⟨F.biUnion (refinePair b),?_,?_⟩
    · rw [ite_eq_right ge]
      exact (Nat.cast_le.mpr (refined_pay b sz cap)).trans a
    intro X Y t
    obtain ⟨p,hp,hx,hy⟩ := inside X Y t
    obtain ⟨q,hq,e⟩ := refine_covers b hx hy t.1 t.2.1 t.2.2.2.2.2
    exact ⟨q,mem_biUnion.mpr ⟨_,hp,hq⟩,e⟩

theorem assemble {b c : ℕ} (hc : ∀ j : ℕ, 0<j → Cheap G b j)
    (hv : 0<vtx) (hs : vtx ≤ n) (ht : n ≤ vtx*vtx)
    (B : Budget G n u vtx b c) (A : Geometry G n c B.z B.l) :
    Nonempty (LayerCovers G n u) := by
  have hn := hv.trans_le hs
  have ex (j : ℕ) (hj : j ∈ Icc 1 n) : HasFamily G n j u vtx := by
    have jp : 0 < j := (mem_Icc.mp hj).1
    by_cases h : j ≤ c
    · exact from_raw (small_raw (hc j jp) B A hj h) hn jp
        (Or.inr (B.small j hj h hn jp))
    have hh := lt_of_not_ge h
    exact from_raw (z := B.z j) (l := B.l j)
      ⟨A.large j,A.large_card _ hj hh,A.unstructured _ hj hh⟩ hn jp (Or.inl (B.large _ hj hh))
  unfold HasFamily at ex
  choose! F hF using ex
  refine ⟨⟨vtx,hv,hs,ht,F,fun j hj => (hF j hj).1,?_⟩⟩
  intro j hj X Y hx hy hd ha h1 h2'
  exact (hF j hj).2 X Y ⟨hx,hy,hd,ha,h1,h2'⟩

def Descriptions (b : ℕ) : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ u : ℕ, 0<u ∧ ∀ C : ℝ, C₀ ≤ C →
    ∃ N₀ : ℕ, ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      N₀ ≤ Fintype.card G →
      let n := ⌈C * scale G⌉₊
      ∃ vtx c : ℕ, 0 < vtx ∧ vtx ≤ n ∧ n ≤ vtx*vtx ∧
        ∃ B : Budget G n u vtx b c, Nonempty (Geometry G n c B.z B.l)

def AllCheap (b : ℕ) : Prop :=
  ∀ (G : Type v) [Group G] [Fintype G], 2 ≤ Fintype.card G →
    ∀ j : ℕ, 0 < j → Cheap G b j

theorem covers_of_cheap {b : ℕ} (g : AllCheap.{v} b)
    (d : Descriptions.{v} b) : CoverBound.{v} := by
  obtain ⟨C,h,u,hu,q⟩ := d
  refine ⟨C,h,u,hu,?_⟩
  intro C' hc
  obtain ⟨N,hn⟩ := q C' hc
  refine ⟨N,?_⟩
  intro G _ _ hg hs
  obtain ⟨_,_,e1,e2,e3,B,⟨A⟩⟩ := hn G hg hs
  exact assemble (g G hg) e1 e2 e3 B A

theorem covers_of_descriptions {b : ℕ} (g : Generation.{v}) (o : OddEstimate.{v} b)
    (d : Descriptions.{v} b) : CoverBound.{v} := by
  refine covers_of_cheap ?_ d
  intro G _ _ hg j hj k
  exact subgroup_count hg (g G).1 (g G).2 (o G j hj)

theorem simultaneous_prescriptions_of_inputs {b : ℕ} (g : Generation.{v}) (o : OddEstimate.{v} b)
    (d : Descriptions.{v} b) : SimultaneousPrescriptions.{v} :=
  simultaneous_prescriptions_of_covers (covers_of_descriptions g o d)

theorem two_primes_of_inputs {b : ℕ} (g : Generation.{v}) (o : OddEstimate.{v} b)
    (d : Descriptions.{v} b) : TwoPrimes.{v} :=
  two_primes_of_covers (covers_of_descriptions g o d)

end PaperII.Power
