module

public import PaperII.Families.Cosets
public import PaperII.Families.Types

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup
variable {A I : Type} [Group A] [Finite A] [Finite I] {m c R t : ℕ}

omit [Finite I] in
theorem same_type_count (hom : HomBound A m c) (K : I → Subgroup A)
    (inj : Function.Injective K) (size : ∀ i, Nat.card (K i) ≤ m)
    (iso : ∀ i j, Nonempty (K i ≃* K j)) : Nat.card I ≤ c := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    let i₀ := Classical.choice h
    let e (i : I) := Classical.choice (iso i₀ i)
    let f (i : I) := (K i).subtype.comp (e i).toMonoidHom
    let _ : Finite (K i₀ →* A) := Finite.of_injective
      (fun r : K i₀ →* A => (r : K i₀ → A)) DFunLike.coe_injective
    have dec (i : I) : (f i).range = K i := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact (e i y).property
      · intro hx
        obtain ⟨y,hy⟩ := (e i).surjective ⟨x,hx⟩
        exact ⟨y,congrArg (fun z : K i => z.val) hy⟩
    exact (Nat.card_le_card_of_injective f (fun i j he => inj (by
      rw [← dec i,← dec j,he]))).trans (hom _ (size i₀))

def tabCost (R t m : ℕ) := (R+1)*((t+1)*(R*m)^(R*t))

theorem overgroup_count (hom : HomBound A m c) (K : I → Subgroup A)
    (inj : Function.Injective K) (size : ∀ i, Nat.card (K i) ≤ m)
    (H : Subgroup A) (le : ∀ i, H ≤ K i)
    (idx : ∀ i, H.relIndex (K i) ≤ R) (hR : 0 < R) (ht : Nat.log 2 m ≤ t) :
    Nat.card I ≤ tabCost R t m * c := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    let i₀ := Classical.choice h
    have hH : Nat.card H ≤ m := (card_le_of_le (le i₀)).trans (size _)
    have hm := (Nat.card_pos (α := H)).trans_le hH
    let T := Σ v : Fin (R+1), Σ k : Fin (t+1), Table H v.val k.val
    have ct : Nat.card T ≤ tabCost R t m := by
      have a (v : Fin (R+1)) (k : Fin (t+1)) :
          Nat.card (Table H v.val k.val) ≤ (R*m)^(R*t) := by
        unfold Table
        rw [Nat.card_fun,Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_fin,← pow_mul]
        apply (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_of_lt_succ v.isLt) hH) _).trans
        exact Nat.pow_le_pow_right (Nat.mul_pos hR hm)
          (Nat.mul_le_mul (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ k.isLt))
      simpa [T,tabCost] using sigma_bound (fun v => sigma_bound (a v))
    have cover (i : I) : ∃ z : T, Describes (K i) z.snd.snd := by
      have hk := (rank_log (K i)).trans ((Nat.log_mono_right (size i)).trans ht)
      obtain ⟨w,hw⟩ := has_table (H.subgroupOf (K i)) (subgroupOfEquivOfLe (le i)).symm
        (show (H.subgroupOf (K i)).index = H.relIndex (K i) from rfl)
      exact ⟨⟨⟨_,Nat.lt_succ_of_le (idx i)⟩,⟨_,Nat.lt_succ_of_le hk⟩,w⟩,hw⟩
    choose code hc using cover
    have bound (z : T) : Nat.card {i // code i = z} ≤ c := by
      have hd (i : {i // code i = z}) : Describes (K i.val) z.snd.snd := by
        rcases i with ⟨i,rfl⟩
        exact hc _
      exact same_type_count hom (fun i => K i.val) (inj.comp Subtype.val_injective)
        (fun _ => size _) (fun i j => same_table (hd i) (hd j))
    exact (fiber_bound code bound).trans (Nat.mul_le_mul_right _ ct)

/-- Stop below the current order cutoff, adjoin one element, and use a single
coset table for the entire residual extension. -/
theorem cut (K : Subgroup A) (hm : 1 ≤ m) (hr : 1 ≤ R) (hk : Nat.card K ≤ m*R) :
    ∃ (J : Subgroup A) (x : A), Nat.card J ≤ m ∧ J ⊔ zpowers x ≤ K ∧
      (J ⊔ zpowers x).relIndex K ≤ R := by
  classical
  let S := {J : Subgroup A | J ≤ K ∧ Nat.card J ≤ m}
  obtain ⟨J,⟨hJ,hc⟩,maxJ⟩ := (Set.toFinite S).exists_maximal
    ⟨⊥,bot_le,by rw [card_bot]; exact hm⟩
  by_cases e : K ≤ J
  · have h' : J ⊔ zpowers (1:A) ≤ K := sup_le hJ (zpowers_le.mpr K.one_mem)
    exact ⟨J,1,hc,h',(relIndex_eq_one.mpr (e.trans le_sup_left)).le.trans hr⟩
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_not_ge hJ e)
  let U := J ⊔ zpowers x
  have hu : U ≤ K := sup_le hJ (zpowers_le.mpr hx)
  have hbig : m ≤ Nat.card U := by
    by_contra! h
    exact hn ((maxJ (y := U) ⟨hu,h.le⟩ le_sup_left)
      ((show zpowers x ≤ U from le_sup_right) (mem_zpowers x)))
  refine ⟨J,x,hc,hu,Nat.le_of_mul_le_mul_right ?_ hm⟩
  have he := relIndex_mul_card U K
  rw [inf_eq_left.mpr hu] at he
  rw [Nat.mul_comm R]
  exact (Nat.mul_le_mul_left _ hbig).trans (he.le.trans hk)

theorem chain_step (hom : HomBound A m c) {l : ℕ} (hl : 1 ≤ l) (hR : 1 ≤ R)
    (ht : Nat.log 2 m ≤ t) :
    small A (min m (l*R)) ≤ small A l * Nat.card A * (tabCost R t m * c) := by
  classical
  let X := {K : Subgroup A // Nat.card K ≤ min m (l*R)}
  let Y := {J : Subgroup A // Nat.card J ≤ l}
  let U (z : Y × A) := z.1.val ⊔ zpowers z.2
  have step (K : X) : ∃ z : Y × A, U z ≤ K.val ∧ (U z).relIndex K.val ≤ R := by
    obtain ⟨J,x,hJ,hx,hi⟩ := cut K.val hl hR ((le_min_iff.mp K.property).2)
    exact ⟨(⟨J,hJ⟩,x),hx,hi⟩
  choose f hf hg using step
  have bound (z : Y × A) : Nat.card {K // f K = z} ≤ tabCost R t m * c := by
    refine overgroup_count hom (fun K => K.val.val)
      (Subtype.val_injective.comp Subtype.val_injective)
      (fun K => (le_min_iff.mp K.val.property).1) (U z) ?_ ?_ hR ht
    · rintro ⟨K,rfl⟩; exact hf _
    · rintro ⟨K,rfl⟩; exact hg _
  apply (fiber_bound f bound).trans
  rw [Nat.card_prod]
  exact le_rfl

end PaperII.Families
