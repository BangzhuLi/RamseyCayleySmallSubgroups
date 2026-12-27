module

public import PaperII.Real
public import PaperII.All

@[expose] public section

/-! Final applications of the general independent-bit theorem to the two
thresholds and the tower, with no external proof parameter. -/
set_option autoImplicit false
namespace PaperII.Families

theorem question12_6 : Question12_6 :=
  question12_6_of_independent_bits PaperII.IID.independent_bits

theorem abelian_iff (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (grow : Grows G) : RealWhp G ↔ RankBound G :=
  abelian_iff_of_independent_bits PaperII.IID.independent_bits G grow

theorem linear_iff (G : ℕ → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (p : ℕ → ℕ) (four : ∀ i, Four (G i) (p i)) (grow : Grows G) :
    RealWhp G ↔ PositiveLiminf G p :=
  linear_iff_of_independent_bits PaperII.IID.independent_bits G p four grow

end PaperII.Families
