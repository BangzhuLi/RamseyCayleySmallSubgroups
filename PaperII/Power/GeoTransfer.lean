module

public import PaperII.Power.GeoRates

@[expose] public section

noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power.Geo

variable {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G]
  {n j z l : ℕ}

omit [Fintype H] [Fintype G] in
theorem cross_map (e : H ≃* G) (X Y : Finset H) :
    (cross (X.image e) (Y.image e)).card ≤ (cross X Y).card := by
  refine (card_le_card (show cross (X.image e) (Y.image e) ⊆ (cross X Y).image e from
    ?_)).trans card_image_le
  intro g hg
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_product.mp h).1
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_product.mp h).2
  exact mem_image.mpr ⟨_,atCross ha hb,by simp⟩

theorem subgroup_image (e : H ≃* G) (I : Subgroup H) :
    elems (I.map (e : H →* G)) = (elems I).image e := by
  ext x
  simp only [elem_iff,Subgroup.mem_map,mem_image]
  rfl

omit [Fintype H] [Fintype G] in
lemma roundtrip (e : H ≃* G) (X : Finset G) : (X.image e.symm).image e = X := by
  rw [image_image,show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply,image_id]

/-- Transport the whole public family by one fixed multiplicative equivalence,
including the actual subgroup and its density bill. -/
theorem small_map (e : H ≃* G) (h : SmallAt H n j z l) :
    SmallAt G n j z l := by
  obtain ⟨F,hF,cover⟩ := h
  let fromG (I : Subgroup G) := I.map (e.symm : G →* H)
  let toG (J : Subgroup H) := J.map (e : H →* G)
  have back (J) : fromG (toG J) = J := by
    unfold fromG toG
    rw [Subgroup.map_map,show (e.symm : G →* H).comp (e : H →* G) = MonoidHom.id H by
      ext x; exact e.symm_apply_apply x,Subgroup.map_id]
  refine ⟨fun I => (F (fromG I)).image (fun S => S.image e),
    fun _ => card_image_le.trans (hF _),?_⟩
  intro X Y hx hy hd
  have hX := card_image_of_injective X e.symm.injective
  have hY := card_image_of_injective Y e.symm.injective
  obtain ⟨I,hi,hc,Z,hz,hz',B,hb,hbn,hs⟩ :=
    cover _ _ (hX.trans hx) (hY.trans hy) ((cross_map e.symm X Y).trans hd)
  refine ⟨toG I,?_,?_,Z.image e,?_,card_image_le.trans hz',B.image e,image_mono _ hb,?_,?_⟩
  · exact (Nat.card_congr (e.subgroupMap I).toEquiv).symm.le.trans hi
  · have he := (cross_map e (elems I) (X.image e.symm)).trans hc
    rw [roundtrip,hX] at he
    unfold toG
    rw [subgroup_image]
    exact he
  · exact mem_image.mpr ⟨Z,by rwa [back],rfl⟩
  · rwa [card_image_of_injective _ e.injective]
  · exact hs.imp (fun h => (image_mono e h).trans (roundtrip e X).subset)
      (fun h => (image_mono e h).trans (roundtrip e Y).subset)

theorem lift_small (h : ∀ (H : Type) [Group H] [Fintype H],
    Fintype.card H = Fintype.card G → SmallAt H n j z l) : SmallAt G n j z l := by
  have move (A : Type) [Fintype A] (e : A ≃ G) : SmallAt G n j z l := by
    let _ : Group A := e.group
    let φ : A ≃* G := e.mulEquiv
    exact small_map φ (h A (Fintype.card_congr e))
  exact move _ (Fintype.equivFin G).symm

end PaperII.Power.Geo
