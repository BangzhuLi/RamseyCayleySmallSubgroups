module

public import PaperII.Families.Hom

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace PaperII.Families
open Subgroup
variable {K H : Type} [Group K] [Group H] {v k : ℕ}

theorem double_order {G : Type} [Group G] [Finite G] {P Q : Subgroup G} (hlt : P < Q) :
    2 * Nat.card P ≤ Nat.card Q := by
  obtain ⟨n,hn⟩ := card_dvd_of_le hlt.le
  have hc := card_lt_of_lt hlt
  rw [hn] at hc ⊢
  have hs : 2 ≤ n := by
    by_contra! h
    exact hc.not_ge (by simpa using Nat.mul_le_mul_left (Nat.card P) (show n ≤ 1 by omega))
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hs

theorem rank_log (G : Type) [Group G] [Finite G] : Group.rank G ≤ Nat.log 2 (Nat.card G) := by
  classical
  have grow (n : ℕ) (hn : n ≤ Group.rank G) :
      ∃ S : Finset G, S.card ≤ n ∧ 2 ^ n ≤ Nat.card (closure (S : Set G)) := by
    induction n with
    | zero => exact ⟨∅,le_rfl,by rw [pow_zero]; exact Nat.card_pos⟩
    | succ n ih =>
      obtain ⟨S,hS,hk⟩ := ih (by omega)
      obtain ⟨x,hx⟩ : ∃ x, x ∉ closure (S : Set G) := by
        by_contra! hall
        have h : closure (S : Set G) = ⊤ := top_unique (fun x _ => hall x)
        exact (show S.card < Group.rank G by omega).not_ge (Group.rank_le h)
      let T := insert x S
      have lt : closure (S : Set G) < closure (T : Set G) := by
        refine lt_of_le_not_ge (closure_mono (Finset.subset_insert x S)) ?_
        exact fun h => hx (h (subset_closure (Finset.mem_insert_self x S)))
      refine ⟨T,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),?_⟩
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 hk).trans (double_order lt)
  obtain ⟨S,_,h⟩ := grow (Group.rank G) le_rfl
  exact Nat.le_log_of_pow_le (by decide) (h.trans (card_le_card_group _))

abbrev Table (H : Type) (v k : ℕ) := Fin k → Fin v → Fin v × H

def Describes (K : Type) [Group K] (w : Table H v k) : Prop :=
  ∃ (r : K →* Equiv.Perm (Fin v × H)) (s : Fin k → Equiv.Perm (Fin v × H)),
    Function.Injective r ∧ closure (Set.range s) = r.range ∧
    ∀ j i h, s j (i,h) = ((w j i).1,(w j i).2 * h)

theorem same_table {K' : Type} [Group K'] {w : Table H v k}
    (h : Describes K w) (h' : Describes K' w) : Nonempty (K ≃* K') := by
  obtain ⟨r,s,hr,hs,hd⟩ := h
  obtain ⟨r',s',hr',hs',hd'⟩ := h'
  have he : s = s' := by
    funext j
    apply Equiv.Perm.ext
    rintro ⟨i,x⟩
    rw [hd,hd']
  have ht : r.range = r'.range := by rw [← hs,← hs',he]
  exact ⟨(MonoidHom.ofInjective hr).trans
    ((MulEquiv.subgroupCongr ht).trans (MonoidHom.ofInjective hr').symm)⟩

theorem coset_coords [Finite K] (P : Subgroup K) (e : H ≃* P) (hv : P.index = v) :
    ∃ E : (Fin v × H) ≃ K, ∀ i x h, E (i,x*h) = E (i,x) * (e h).val := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (K ⧸ P)
  let _ := Fintype.ofEquiv P e.symm.toEquiv
  let g : Fin v ≃ (K ⧸ P) := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← index_eq_card]; exact hv)).symm
  let f : Fin v × H → K := fun z => (g z.1).out * (e z.2).val
  have eq (z : Fin v × H) : (↑(f z) : K ⧸ P) = g z.1 := by
    apply Eq.trans _ (QuotientGroup.out_eq' (g z.1))
    symm
    rw [QuotientGroup.eq]
    simp [f]
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i = j := g.injective ((eq _).symm.trans
      ((congrArg (fun z : K => (↑z : K ⧸ P)) h).trans (eq _)))
    subst j
    exact Prod.ext rfl (e.injective (Subtype.ext (mul_left_cancel h)))
  have hc : Fintype.card (Fin v × H) = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,
      Nat.card_congr e.toEquiv,← hv,index_mul_card]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩),?_⟩
  intro i x h
  change f (i,x*h) = f (i,x) * _
  simp [f,mul_assoc]

theorem has_table [Finite K] (P : Subgroup K) (e : H ≃* P) (hv : P.index = v) :
    ∃ w : Table H v (Group.rank K), Describes K w := by
  classical
  obtain ⟨E,hE⟩ := coset_coords P e hv
  let r : K →* Equiv.Perm (Fin v × H) :=
    { toFun := fun x => E.symm.permCongr (Equiv.mulLeft x)
      map_one' := by
        apply Equiv.Perm.ext
        intro z
        change E.symm (1 * E z) = z
        simp
      map_mul' := by
        intro x y
        apply Equiv.Perm.ext
        intro z
        change E.symm ((x*y) * E z) = E.symm (x * E (E.symm (y * E z)))
        simp [mul_assoc] }
  have hr : Function.Injective r := by
    intro x y h
    have hh : E.symm (x * E (E.symm 1)) = E.symm (y * E (E.symm 1)) :=
      congrArg (fun u : Equiv.Perm (Fin v × H) => u (E.symm 1)) h
    simpa using E.symm.injective hh
  obtain ⟨S,hS,hg⟩ := Group.rank_spec K
  let u := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)
  let t : Fin (Group.rank K) → K := fun j => (u.symm j).val
  have ht : Set.range t = (S : Set K) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact (u.symm j).property
    · intro hx
      exact ⟨u ⟨x,hx⟩,by simp [t]⟩
  let w : Table H v (Group.rank K) := fun j i => r (t j) (i,1)
  refine ⟨w,r,r ∘ t,hr,?_,?_⟩
  · rw [Set.range_comp,ht,← MonoidHom.map_closure,hg,Subgroup.map_top]
  intro j i h
  change E.symm (t j * E (i,h)) = _
  apply E.injective
  rw [E.apply_symm_apply,hE,Prod.mk.eta]
  have hw : E (w j i) = t j * E (i,1) := E.apply_symm_apply _
  have hx := hE i 1 h
  rw [one_mul] at hx
  rw [hw,hx,mul_assoc]
end PaperII.Families
