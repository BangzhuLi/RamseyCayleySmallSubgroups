module

public import PaperII.Power.SeedTable
public import Ramsey.Words

@[expose] public section

noncomputable section
open scoped Classical
open Finset Ramsey.Growth Ramsey.Words
namespace PaperII.Power.Geo
variable {G : Type*} [Group G] {X Y : Finset G} {n j k : ℕ}

/-- The first coordinate of the output uses the chosen representative
of g. Multiplication recovers g before cancellation recovers y. -/
theorem cross_injection (X Y : Finset G) :
    (delta X).card * Y.card ≤ (cross X Y).card * (cross Y X).card := by
  have ex (g : G) (hg : g ∈ delta X) : ∃ x ∈ X, x*g ∈ X := by
    obtain ⟨⟨x,z⟩,h,rfl⟩ := mem_image.mp hg
    exact ⟨x,(mem_product.mp h).1,by simpa [leftDiff] using (mem_product.mp h).2⟩
  choose! a ha using ex
  let f (p : G × G) := ((a p.1)⁻¹*p.2,p.2⁻¹*(a p.1*p.1))
  have back (p) : (f p).1 * (f p).2 = p.1 := by simp [f,mul_assoc]
  rw [← card_product,← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨g,y⟩ h
    obtain ⟨hg,hy⟩ := mem_product.mp h
    exact mem_product.mpr ⟨atCross (ha g hg).1 hy,atCross hy (ha g hg).2⟩
  · intro p _ q _ eq
    have e : p.1 = q.1 := (back p).symm.trans ((congrArg (fun z : G × G => z.1*z.2)
      eq).trans (back q))
    have e' : (a p.1)⁻¹*p.2 = (a q.1)⁻¹*q.2 := congrArg Prod.fst eq
    rw [e] at e'
    exact Prod.ext e (mul_left_cancel e')

theorem doubling (hn : 0 < n) (hx : X.card = n) (hy : Y.card = n)
    (hd : (cross X Y).card ≤ j*n) : (delta X).card ≤ j^2 * X.card := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Y.card by omega)
  exact (cross_injection X Y).trans ((Nat.mul_le_mul hd ((reverse_size X Y).trans hd)).trans_eq
    (by rw [hx,hy]; ring))

/-- Arbitrary subsets T of R⁴. Inversion occurs only on T, without
normality. For a subgroup one can invert inside T instead. -/
theorem dense_cost (hx : 0 < X.card) (hk : 0 < k)
    (hd : (delta X).card ≤ k*X.card) {T : Finset G}
    (hT : T ⊆ power (power (popular X k) 2) 4) (hi : ∀ t ∈ T, t⁻¹ ∈ T) :
    (cross T X).card ≤ 2^12*k^22*X.card := by
  let S := popular X k
  let R := power S 2
  obtain ⟨_,_,E,_,he,hx'⟩ := from_small_doubling X k hx hk hd
  have inc : cross T X ⊆ times (power S 10) E := by
    intro z hz
    obtain ⟨⟨t,x⟩,hh,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    obtain ⟨r,hr,e,hh',eq⟩ := mem_times.mp (hx' h₂)
    have p : t⁻¹*r ∈ power R (4+1) := by
      rw [power_add,power_one]
      exact mem_times.mpr ⟨_,hT (hi t h₁),_,hr,rfl⟩
    unfold R at p
    rw [power_mul] at p
    exact mem_times.mpr ⟨_,p,_,hh',by change t⁻¹*r*e = t⁻¹*x; rw [mul_assoc,eq]⟩
  exact (card_le_card inc).trans ((prod_size ..).trans ((Nat.mul_le_mul
    (power_bound X k 9 hx hd) he).trans_eq (by ring)))

variable [Fintype G]

theorem kernel_size {I : Subgroup G} {P : Finset G} (hp : (I : Set G) ⊆ P) :
    Nat.card I ≤ P.card := by
  rw [Nat.card_eq_fintype_card,← card_univ]
  exact card_le_card_of_injOn (fun i : I => (i:G)) (fun i _ => hp i.property)
    (fun _ _ _ _ he => Subtype.ext he)

theorem structure_data {rank mult : ℕ}
    (hstruct : StructureInput G (129*(j^2)^10) rank mult)
    (hn : 0 < n) (hj : 1 ≤ j) (hx : X.card = n) (hy : Y.card = n)
    (hd : (cross X Y).card ≤ j*n) (hcap : 256*n*j^30 ≤ n^2) :
    ∃ I : Subgroup G, Nat.card I ≤ 256*n*j^30 ∧
      (cross (elems I) X).card ≤ densityLoss j * X.card ∧
      ∃ D ∈ errorPool {I} rank (n^2), ∃ p : G → G,
        (X.image p).card ≤ 4*(j^2)^3*mult ∧ ∀ x ∈ X, x*(p x)⁻¹ ∈ D := by
  have small := doubling hn hx hy hd
  have hx' : 0 < X.card := by omega
  have hk : 0 < j^2 := Nat.pow_pos hj
  obtain ⟨P,W,hP,hcover,hW,r,hr,I,v,ok,box⟩ :=
    hstruct _ (from_small_doubling X _ hx' hk small).1
  obtain ⟨hpc,_,rep,_,hrep,he⟩ :=
    partition_from_structure X _ hx' hk small W P box.inv_mem hcover hP
  have hsize : P.card ≤ 256*n*j^30 := hpc.trans_eq (by rw [hx]; ring)
  have hi : elems I ⊆ P := fun _ h => box.kernel_subset (elem_iff.mp h)
  have inv : ∀ t ∈ elems I, t⁻¹ ∈ elems I :=
    fun _ ht => elem_iff.mpr (I.inv_mem (elem_iff.mp ht))
  have hm := box.mem_pool (hsize.trans hcap) (mem_singleton_self I) hr
  let p (x : G) := if h : x ∈ X then (rep ⟨x,h⟩).val else x
  have hp (x : G) (hx : x ∈ X) : p x = (rep ⟨x,hx⟩).val := by simp [p,hx]
  refine ⟨I,(kernel_size box.kernel_subset).trans hsize,
    dense_cost hx' hk small (hi.trans hP) inv, times P (P.image Inv.inv),
    mem_image.mpr ⟨P,mem_filter.mpr ⟨hm,hsize.trans hcap⟩,rfl⟩,p,?_,?_⟩
  · refine (card_le_card (show X.image p ⊆ (univ.image rep).image Subtype.val from ?_)).trans
      (card_image_le.trans (hrep.trans (Nat.mul_le_mul_left _ hW)))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem_image_of_mem rep (mem_univ ⟨x,hx⟩),(hp x hx).symm⟩
  intro x hx
  rw [hp x hx]
  exact he ⟨x,hx⟩
end PaperII.Power.Geo
