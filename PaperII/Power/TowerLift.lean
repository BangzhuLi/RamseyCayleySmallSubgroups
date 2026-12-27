module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

noncomputable section
open Subgroup Group
open scoped Classical
namespace PaperII.Power.Tower
universe u v
variable {E : Type u} {D : Type v} [Group E] [Group D]

lemma imageFull (f : E →* D) (hf : Function.Surjective f)
    (H : Subgroup E) (h : H ⊔ f.ker = ⊤) : H.map f = ⊤ := by
  have a := congrArg (Subgroup.map f) h
  rwa [Subgroup.map_sup, (Subgroup.map_eq_bot_iff f.ker (f := f)).mpr le_rfl, sup_bot_eq, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hf] at a

lemma fullCard (f : E →* D) (hf : Function.Surjective f) :
    Nat.card E = Nat.card f.ker * Nat.card D := by
  rw [← f.ker.card_mul_index, index_ker, MonoidHom.range_eq_top.mpr hf, card_top]

lemma minimalEpi [Finite E] [Group.IsSolvable D] (f : E →* D) (hf : Function.Surjective f)
    (h : ∀ H : Subgroup E, H.map f = ⊤ → H = ⊤)
    (hd : (Nat.card D).Coprime 6) : Group.IsSolvable E ∧ (Nat.card E).Coprime 6 := by
  have hn (p : ℕ) [Fact p.Prime] (P : Sylow p f.ker) :
      ((P : Subgroup f.ker).map f.ker.subtype).Normal :=
    normalizer_eq_top_iff.mp (h _ (imageFull f hf _ (Sylow.normalizer_sup_eq_top P)))
  have nil : Group.IsNilpotent f.ker := by
    have q := (Group.isNilpotent_of_finite_tfae (G := f.ker)).out 1 4
    rw [q]
    exact fun p _ P => (hn p P).of_map_subtype
  refine ⟨Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [subtype_range]), ?_⟩
  have aux (p : ℕ) [hp : Fact p.Prime] (h6 : p ∣ 6) : p.Coprime (Nat.card f.ker) := by
    let P : Sylow p f.ker := Classical.arbitrary _
    let T := (P : Subgroup f.ker).map f.ker.subtype
    have normal : T.Normal := hn p P
    have cop : (Nat.card T).Coprime T.index := by
      unfold T
      rw [card_map_of_injective f.ker.subtype_injective, index_map_subtype, index_ker,
        MonoidHom.range_eq_top.mpr hf, card_top]
      refine P.card_coprime_index.mul_right ?_
      obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp P.isPGroup
      rw [ha]
      exact (Nat.Coprime.of_dvd_left h6 hd.symm).pow_left _
    obtain ⟨H,hH⟩ := exists_right_complement'_of_coprime cop
    have he := h H (imageFull f hf _ (top_unique (hH.sup_eq_top.ge.trans
      (sup_le (map_subtype_le _ |>.trans le_sup_right) le_sup_left))))
    have t0 : T = ⊥ := bot_unique (fun x hx => Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hH.disjoint hx (he.ge (mem_top _))))
    apply hp.out.coprime_iff_not_dvd.mpr
    intro d
    apply P.ne_bot_of_dvd_card d
    apply map_injective f.ker.subtype_injective
    rw [Subgroup.map_bot]
    exact t0
  rw [fullCard f hf]
  exact ((aux 2 (by decide)).mul_left (aux 3 (by decide))).symm.mul_left hd

lemma smallLift [Finite E] [Group.IsSolvable D] (f : E →* D) (hf : Function.Surjective f)
    (hd : (Nat.card D).Coprime 6) :
    ∃ B : Subgroup E, B.map f = ⊤ ∧ Group.IsSolvable B ∧ (Nat.card B).Coprime 6 := by
  obtain ⟨B,hB,hmin⟩ := (Set.toFinite {B : Subgroup E | B.map f = ⊤}).exists_minimal
    ⟨⊤, show (⊤ : Subgroup E).map f = ⊤ by rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr hf]⟩
  change B.map f = ⊤ at hB
  refine ⟨B,hB,minimalEpi (f.comp B.subtype) ?_ ?_ hd⟩
  · intro d
    obtain ⟨x,hx,e⟩ := show d ∈ B.map f by rw [hB]; exact mem_top _
    exact ⟨⟨x,hx⟩,e⟩
  · intro H hH
    apply map_injective B.subtype_injective
    rw [Subgroup.map_top,subtype_range]
    exact le_antisymm (map_subtype_le H)
      (hmin (show (H.map B.subtype).map f = ⊤ by rw [Subgroup.map_map]; exact hH) (map_subtype_le H))


def Weight (E : Type u) [Group E] (n : ℕ) : Prop :=
  ∃ B : Subgroup E, Group.IsSolvable B ∧ (Nat.card B).Coprime 6 ∧ n ≤ Nat.card B

lemma embedWeight {n : ℕ} (f : E →* D) (hf : Function.Injective f) (h : Weight E n) :
    Weight D n := by
  obtain ⟨B,hs,hc,hn⟩ := h
  refine ⟨B.map f,Group.isSolvable_of_surjective (f.subgroupMap_surjective B),?_⟩
  rw [card_map_of_injective hf]
  exact ⟨hc,hn⟩

lemma liftWeight [Finite E] {n : ℕ} (f : E →* D) (hf : Function.Surjective f)
    (h : Weight D n) : Weight E n := by
  obtain ⟨B,hs,hc,hn⟩ := h
  obtain ⟨J,hJ,s,c⟩ := smallLift (f.subgroupComap B) (f.subgroupComap_surjective B hf) hc
  apply embedWeight _ (B.comap f).subtype_injective
  refine ⟨J,s,c,hn.trans (Nat.le_of_dvd Nat.card_pos ?_)⟩
  have a := J.card_map_dvd (f.subgroupComap B)
  rwa [hJ,card_top] at a

lemma pushWeight [Finite E] {n : ℕ} (U : Subgroup E) [U.Normal]
    [Group.IsSolvable U] (hc : (Nat.card U).Coprime 6) (h : Weight (E ⧸ U) n) :
    Weight E (Nat.card U * n) := by
  obtain ⟨B,hs,hb,hn⟩ := h
  let q := QuotientGroup.mk' U
  let J := B.comap q
  let g := q.subgroupComap B
  have uk : U ≤ J := by
    intro x hx
    change q x ∈ B
    have he : x ∈ q.ker := by rwa [QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker.mp he]
    exact B.one_mem
  have e : g.ker = U.subgroupOf J := by
    ext x
    change g x = 1 ↔ (x : E) ∈ U
    have eq : q (x : E) = 1 ↔ (x : E) ∈ U := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subtype.ext_iff.trans eq
  have sk : Group.IsSolvable g.ker := by
    rw [e]
    exact Group.isSolvable_of_surjective (f := (subgroupOfEquivOfLe uk).symm.toMonoidHom) (subgroupOfEquivOfLe uk).symm.surjective
  have size := fullCard g (q.subgroupComap_surjective B (QuotientGroup.mk'_surjective U))
  rw [e, Nat.card_congr (subgroupOfEquivOfLe uk).toEquiv] at size
  refine ⟨J,Group.isSolvable_of_ker_le_range g.ker.subtype g (by rw [subtype_range]),?_⟩
  rw [size]
  exact ⟨hc.mul_left hb,Nat.mul_le_mul_left _ hn⟩

lemma sylowLift [Finite E] {n p : ℕ} [Fact p.Prime] (cp : p.Coprime 6)
    (N : Subgroup E) [N.Normal] (P : Sylow p N) (h : Weight (E ⧸ N) n) :
    Weight E (Nat.card (P : Subgroup N) * n) := by
  let U := (P : Subgroup N).map N.subtype
  let T := normalizer (U : Set E)
  let V := U.subgroupOf T
  have ut : U ≤ T := le_normalizer
  have vn : V.Normal := (normal_subgroupOf_iff_le_normalizer ut).mpr le_rfl
  have ve : Nat.card V = Nat.card (P : Subgroup N) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe ut).toEquiv]
    exact card_map_of_injective N.subtype_injective
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have nil := (IsPGroup.of_card (ve.trans hk)).isNilpotent
  let q := QuotientGroup.mk' N
  let f := q.comp T.subtype
  have hf : Function.Surjective f := by
    have a : T.map q = ⊤ := imageFull q (QuotientGroup.mk'_surjective N) T
      (by rw [QuotientGroup.ker_mk']; exact Sylow.normalizer_sup_eq_top P)
    intro y
    obtain ⟨x,hx,e⟩ := show y ∈ T.map q by rw [a]; exact mem_top _
    exact ⟨⟨x,hx⟩,e⟩
  have vk : V ≤ f.ker := by
    intro x hx
    change (x : E) ∈ q.ker
    rw [QuotientGroup.ker_mk']
    exact map_subtype_le _ hx
  let g := QuotientGroup.lift V f vk
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨QuotientGroup.mk' V x,hx⟩
  rw [← ve]
  exact embedWeight _ T.subtype_injective
    (pushWeight V (by rw [ve,hk]; exact cp.pow_left _) (liftWeight g hg h))

end PaperII.Power.Tower
