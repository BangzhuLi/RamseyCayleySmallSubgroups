module

public import PaperII.Power.PrimeJump

@[expose] public section

/-! Keep the initial subgroup throughout the simple-image recursion. -/
noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

def Relative (D : Type v) [Group D] (s : ℕ) :=
  ∀ H : Subgroup D, (¬ 2 ∣ H.index) → (¬ 3 ∣ H.index) →
    ∃ (k : ℕ) (w : Fin k → D), k ≤ s ∧
      ∀ T : Subgroup D, H ≤ T → (∀ i, w i ∈ T) → T = ⊤

lemma restrictIndex [Finite E] (H K : Subgroup E) [K.Normal] :
    H.relIndex K ∣ H.index := by
  have a := relIndex_inf_mul_relIndex H K ⊤
  have b := relIndex_inf_mul_relIndex K H ⊤
  rw [inf_top_eq, relIndex_top_right, relIndex_top_right] at a b
  rw [inf_comm] at b
  have d : K.relIndex H ∣ K.index := relIndex_dvd_index_of_normal K H
  obtain ⟨k,e⟩ := d
  have eq := a.trans b.symm
  rw [e, mul_left_comm] at eq
  exact ⟨k,(Nat.eq_of_mul_eq_mul_left (K.subgroupOf H).index_pos eq).symm⟩

lemma imageIndex [Finite E] (H K : Subgroup E) [K.Normal]
    (f : E →* D) (hf : K.map f = ⊤) :
    ((K ⊓ H : Subgroup E).map f).index ∣ H.index := by
  have sur : Function.Surjective (f.comp K.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,subtype_range,hf]
  have h := (H.subgroupOf K).index_map_dvd sur
  rw [← Subgroup.map_map,subgroupOf_map_subtype,inf_comm] at h
  exact h.trans (restrictIndex H K)

lemma relativePeel [Finite E] [Nontrivial D] {s : ℕ} (rel : Relative D s)
    (cover : ∀ K : Subgroup E, K.Normal → K ≠ ⊥ → ∃ f : E →* D, K.map f = ⊤)
    (H : Subgroup E) (h2 : ¬ 2 ∣ H.index) (h3 : ¬ 3 ∣ H.index)
    (K : Subgroup E) (nk : K.Normal) :
    ∃ (t k : ℕ) (w : Fin k → E), Nat.card K = Nat.card D ^ t ∧ k ≤ s*t ∧
      ∀ T : Subgroup E, H ≤ T → (∀ i, w i ∈ T) → K ≤ T := by
  by_cases e : K = ⊥
  · exact ⟨0,0,Fin.elim0,by rw [e,card_bot,pow_zero],Nat.zero_le _,
      fun _ _ _ => e.le.trans bot_le⟩
  obtain ⟨f,hf⟩ := cover K nk e
  have lt : K ⊓ f.ker < K := by
    apply lt_of_le_not_ge inf_le_left
    intro h
    exact top_ne_bot (hf.symm.trans ((Subgroup.map_eq_bot_iff K).mpr (h.trans inf_le_right)))
  obtain ⟨t,k,w,card,le,gen⟩ := relativePeel rel cover H h2 h3 (K ⊓ f.ker) inferInstance
  have d := imageIndex H K f hf
  obtain ⟨l,v,ll,g⟩ := rel _ (fun h => h2 (h.trans d)) (fun h => h3 (h.trans d))
  have lift (i : Fin l) : ∃ x : E, x ∈ K ∧ f x = v i := by
    change v i ∈ K.map f
    rw [hf]
    exact mem_top _
  choose z hz ez using lift
  refine ⟨t+1,k+l,Fin.append w z,?_,?_,?_⟩
  · rw [cutCard f K hf,card,pow_succ]
  · rw [Nat.mul_succ]; exact Nat.add_le_add le ll
  intro T ht hw
  have i : K ⊓ f.ker ≤ T := gen T ht (fun j => by simpa using hw (Fin.castAdd l j))
  intro x hx
  have im : (K ⊓ T : Subgroup E).map f = ⊤ :=
    g _ (map_mono (inf_le_inf_left K ht))
      (fun j => ⟨z j,⟨hz j,by simpa using hw (Fin.natAdd k j)⟩,ez j⟩)
  obtain ⟨y,⟨ky,ty⟩,ey⟩ := show f x ∈ (K ⊓ T : Subgroup E).map f by rw [im]; exact mem_top _
  exact (T.mul_mem_cancel_right (T.inv_mem ty)).mp (show x*y⁻¹ ∈ T from
    i ⟨K.mul_mem hx (K.inv_mem ky),by change f (x*y⁻¹) = 1; rw [map_mul,map_inv,ey,mul_inv_cancel]⟩)
termination_by Nat.card K
decreasing_by exact Subgroup.card_lt_of_lt lt

end PaperII.Power.Tower
