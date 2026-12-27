module

public import PaperII.Power.BudgetInterface
public import Ramsey.Merging

@[expose] public section

/-! Contract a matching on half of X. Only the O(j) difference names are
paid for. The matching and the resulting subset are never transmitted. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperII.Power.Geo
variable {G : Type*} [Group G] {X Y : Finset G} {n j : ℕ}

lemma atCross {x y : G} (hx : x ∈ X) (hy : y ∈ Y) : x⁻¹*y ∈ cross X Y :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

def struck (V : Finset G) (x g : G) : Prop := x*g ∈ V

theorem matching (hn : 0 < n) (hx : X.card = n) (hy : Y.card = n)
    (hd : (cross X Y).card ≤ j*n) :
    ∃ A ⊆ X, n ≤ 2*A.card ∧ ∃ r : G → G, Set.InjOn r A ∧ A.image r ⊆ Y ∧
      ∃ T : Finset G, T.card ≤ 2*j ∧ ∀ x ∈ A, x⁻¹*r x ∈ T := by
  let D := cross X Y
  have ne : D.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
    exact ⟨_,atCross hx hy⟩
  have build (i : ℕ) :
      ∃ A ⊆ X, (n ≤ 2*A.card ∨ i*n ≤ 4*j*A.card) ∧
      ∃ r : G → G, Set.InjOn r A ∧ A.image r ⊆ Y ∧
      ∃ T : Finset G, T.card ≤ i ∧ ∀ x ∈ A, x⁻¹*r x ∈ T := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,Or.inr (by simp),id,Set.injOn_id _,by simp,∅,by simp⟩
    | succ i ih =>
      obtain ⟨A,ha,e,r,hr,hs,T,ht,he⟩ := ih
      by_cases h : n ≤ 2*A.card
      · exact ⟨A,ha,Or.inl h,r,hr,hs,T,by omega,he⟩
      let U := X \ A
      let V := Y \ A.image r
      have hu : n ≤ 2*U.card := by unfold U; rw [card_sdiff_of_subset ha]; omega
      have hv : n ≤ 2*V.card := by
        unfold V
        rw [card_sdiff_of_subset hs,card_image_of_injOn hr]
        omega
      let hit := struck V
      have hitmany (x) (hxu : x ∈ U) : D.card ≤ 2*j*(D.filter (hit x)).card := by
        have hv' : V.card ≤ (D.filter (hit x)).card := by
          apply card_le_card_of_injOn (fun y => x⁻¹*y)
          · intro y yv
            exact mem_filter.mpr ⟨atCross (mem_sdiff.mp hxu).1 (mem_sdiff.mp yv).1,
              by simpa [hit,struck] using yv⟩
          · exact fun _ _ _ _ eq => mul_left_cancel eq
        exact hd.trans ((Nat.mul_le_mul_left j (hv.trans (Nat.mul_le_mul_left 2 hv'))).trans_eq
          (by ring))
      obtain ⟨g,_,hg⟩ := Ramsey.Merging.greedy_step U D hit (2*j) ne hitmany
      let B := U.filter (fun x => hit x g)
      have hB (x) (hx : x ∈ B) : x ∈ X ∧ x ∉ A ∧ x*g ∈ V := by
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,he⟩
      have dis : Disjoint A B := disjoint_left.mpr fun x ha hb => (hB x hb).2.1 ha
      let f (x : G) := if x ∈ A then r x else x*g
      have f1 (x) (hx : x ∈ A) : f x = r x := ite_eq_left hx
      have f2 (x) (hx : x ∈ B) : f x = x*g := ite_eq_right (hB x hx).2.1
      have sep (x) (hx : x ∈ A) (y) (hy : y ∈ B) : f x ≠ f y := by
        rw [f1 x hx,f2 y hy]
        exact fun eq => (mem_sdiff.mp (hB y hy).2.2).2 (eq ▸ mem_image_of_mem r hx)
      refine ⟨A ∪ B,union_subset ha (fun x hh => (hB x hh).1),Or.inr ?_,f,?_,?_,
        insert g T,(card_insert_le ..).trans (by omega),?_⟩
      · rw [card_union_of_disjoint dis,Nat.succ_mul,mul_add]
        exact Nat.add_le_add (e.resolve_left h) ((hu.trans (Nat.mul_le_mul_left 2 hg)).trans_eq
          (show 2*(2*j*B.card) = 4*j*B.card by ring))
      · intro x hx y hy eq
        rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
        · exact hr hx hy ((f1 x hx).symm.trans (eq.trans (f1 y hy)))
        · exact (sep x hx y hy eq).elim
        · exact (sep y hy x hx eq.symm).elim
        exact mul_right_cancel ((f2 x hx).symm.trans (eq.trans (f2 y hy)))
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        rcases mem_union.mp hx with hx|hx
        · rw [f1 x hx]; exact hs (mem_image_of_mem _ hx)
        rw [f2 x hx]; exact (mem_sdiff.mp (hB x hx).2.2).1
      · intro x hx
        rcases mem_union.mp hx with hx|hx
        · rw [f1 x hx]; exact mem_insert_of_mem (he _ hx)
        rw [f2 x hx,inv_mul_cancel_left]; exact mem_insert_self ..
  obtain ⟨A,ha,e,rest⟩ := build (2*j)
  refine ⟨A,ha,e.elim id (fun h => ?_),rest⟩
  have hp : 0 < j := Nat.pos_of_ne_zero (by
    intro hh
    have := card_pos.mpr ne
    change D.card ≤ _ at hd
    rw [hh,zero_mul] at hd
    omega)
  exact Nat.le_of_mul_le_mul_left (h.trans_eq (show 4*j*A.card = 2*j*(2*A.card) by ring))
    (by omega)

end PaperII.Power.Geo
