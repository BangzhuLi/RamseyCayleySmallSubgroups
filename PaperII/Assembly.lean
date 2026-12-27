module

public import PaperII.Cost
public import PaperII.Orbits

@[expose] public section

namespace PaperII.IID
open Ramsey.Scales Ramsey.Words Ramsey.Gupta Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096

def Boxes (c d : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (j : ℕ), 1 ≤ j →
    ∃ r w : ℕ, StructureInput G (129*j^10) r w ∧
      r ≤ c*tau j^d ∧ w ≤ 2^(c*tau j^d)

theorem boxes_of_word_box (h : GlobalWordBox) : ∃ c d, Boxes c d := by
  refine ⟨(2^32)^23120000,23120000,?_⟩
  intro G _ _ j hj
  refine ⟨_,_,structure_of_global h _ (Nat.mul_pos (by decide) (Nat.pow_pos hj)),
    gupta_power (by decide),Nat.pow_le_pow_right (by decide) (gupta_power le_rfl)⟩

theorem kernel_budget {G : Type} [Group G] [Fintype G] {n b C j : ℕ}
    (hn : 1 ≤ n) (en : n = Nat.log 2 (Nat.card G))
    (hg : small G ≤ (Nat.card G)^b) :
    ∃ K : Finset (Subgroup G), CoversKernels K (256*j^15*(C*n)) ∧
      K.card ≤ (Fintype.card G)^b * (Fintype.card G)^(8+tau C+15*tau j) := by
  classical
  obtain ⟨K,hK,he⟩ := kernel_list (G:=G) n (8+tau C+15*tau j) hn
  refine ⟨K,?_,?_⟩
  · intro H T hs ht
    apply he
    have hh : Nat.card H ≤ T.card := by
      rw [Nat.card_eq_fintype_card]
      exact (Set.toFinset_card (H : Set G)).symm.le.trans
        (card_le_card (fun x hx => hs (Set.mem_toFinset.mp hx)))
    refine (hh.trans ht).trans ?_
    calc
      _ ≤ 256*(2^tau j)^15*(2^tau C*n) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt_pow_tau _).le _))
        (Nat.mul_le_mul_right _ (lt_pow_tau _).le)
      _ = _ := by rw [pow_add,pow_add,mul_comm 15, pow_mul]; ring
  · apply hK.trans
    apply Nat.mul_le_mul_right
    rw [en, ← Nat.card_eq_fintype_card]
    exact hg

theorem cover_range {b R c d C : ℕ} (box : Boxes c d)
    (hR : ∀ j ≥ 1, c*tau j^d ≤ R*j) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      n = Nat.log 2 (Nat.card G) → small G ≤ Nat.card G ^ b →
      Fintype.card G ≤ 2^(2*n) → 1 ≤ C → 64 ≤ C*n →
      ∀ j, 1 ≤ j → j ≤ 128*tlog n → Cover G n (rate b R C) (C*n) j := by
  obtain ⟨U,hu⟩ := cap_le C
  obtain ⟨V,hv⟩ := bandLog_quartic c d
  obtain ⟨W,hw⟩ := polylog (K := (4 + labelRate R)*128) (D := 1)
  refine ⟨U+V+W+2,?_⟩
  intro n hn G _ _ _ en hg hN hC hm j hj hjt
  have hn2 : 2 ≤ n := by omega
  obtain ⟨r,w,hbox,hr,hwm⟩ := box G j hj
  let s := 4*j^3*w
  have hs : s*tau n ≤ n := rows_small (hv n (by omega)) hjt hwm rfl
  have hsn : s ≤ n := (Nat.le_mul_of_pos_right _ (by unfold tau; omega)).trans hs
  have hl : labelsCost j s ≤ labelRate R*j := labels_le hj
    (Nat.mul_le_mul_left _ (hwm.trans (Nat.pow_le_pow_right (by decide) (hR j hj))))
  have hp : (4+labelRate R)*j ≤ n := by
    have h := hw n (by omega)
    rw [pow_one,mul_assoc] at h
    exact (Nat.mul_le_mul_left _ (hjt.trans (Nat.mul_le_mul_left _
      (by unfold tlog tau; omega)))).trans h
  rw [add_mul] at hp
  have hja : j ≤ C*n := le_trans (by omega : j ≤ n) (Nat.le_mul_of_pos_left _ hC)
  obtain ⟨K,hK,hk⟩ := kernel_budget (C:=C) (j:=j) (by omega) en hg
  have hc := hu n (by omega) j hjt
  exact finite_cover hn2 hm hj hja (by omega) le_rfl hc le_rfl hsn hl (by omega) hK hbox
    (charge hn2 hj hN hc (hr.trans (hR j hj)) hk hs)

theorem from_boxes {c d : ℕ} (box : Boxes c d) : IndependentBits := by
  classical
  intro b
  obtain ⟨R,hR⟩ := polylog_linear c d
  obtain ⟨u₀,hmid⟩ := exp_base 96
  let u := u₀+1
  have hu : 1 ≤ u := by unfold u; omega
  obtain ⟨C₁,hC₁⟩ := rate_eventually b R u
  obtain ⟨C₂,hC₂⟩ := exp_base (96*u)
  refine ⟨C₁+C₂+64*100000+1,by omega,?_⟩
  intro C hC
  have hcp : 1 ≤ C := by omega
  obtain ⟨W,hW⟩ := work_eventually
  obtain ⟨M,hM⟩ := cover_range (b:=b) (C:=C) box hR
  let T := u*C+(6*C+1)+64
  refine ⟨2^(M+W+2^T+2),?_⟩
  intro G _ _ _ hcard hg
  let _ := Fintype.ofFinite G
  let n := Nat.log 2 (Nat.card G)
  have hn : M+W+2^T+2 ≤ n := Nat.le_log_of_pow_le (by decide) hcard
  have hpT := Nat.two_pow_pos T
  have ht : T ≤ tlog n := Nat.le_log_of_pow_le (by decide) (by omega : 2^T ≤ n)
  have htl : T ≤ n := ht.trans (Nat.log_le_self _ _)
  have hN : Fintype.card G ≤ 2^(2*n) := by
    rw [← Nat.card_eq_fintype_card]
    have hf : Nat.card G < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact hf.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 64 ≤ C*n := (show 64 ≤ n by unfold T at htl; omega).trans
    (Nat.le_mul_of_pos_left _ hcp)
  have hCT : u*C ≤ tlog n := by unfold T at ht; omega
  have hct := (Nat.le_mul_of_pos_left C hu).trans hCT
  exact tail_of_bad (wide_transfer (n:=n) (C:=C) (u:=u) (a:=rate b R C) (c:=100000) local_estimate hN (global_estimate G hm hct)
    (hM n (by omega) G rfl hg hN hcp hm) (hW n (by omega))
    (show 4 ≤ tlog n by unfold T at ht; omega) (show 6*C+1 ≤ n by unfold T at htl; omega) hCT hu
    (hC₁ C (by omega)) (by omega) (hC₂ C (by omega))
    (fun j hj => hmid j (by unfold u at hj; omega)))

theorem from_word_box (h : GlobalWordBox) : IndependentBits := by
  obtain ⟨_,_,box⟩ := boxes_of_word_box h
  exact from_boxes box
end PaperII.IID
