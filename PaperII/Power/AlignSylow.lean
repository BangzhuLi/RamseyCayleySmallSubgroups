module

public import PaperII.Power.SectionCode

@[expose] public section

/-! One relative element suffices to align *two* independently chosen
Sylows, by conjugating the entire witness list at the same time. -/
noncomputable section
namespace PaperII.Power.Flex
open Tower Subgroup
open scoped Classical Pointwise
universe u
variable {S : Type u} [Group S] [Finite S] {p a : ℕ}

lemma copySylow (H : Subgroup S) [hp : Fact p.Prime] (h : ¬ p ∣ H.index)
    (P : Sylow p S) : ∃ g : S, ∀ x ∈ (P : Subgroup S), ∃ y ∈ H, g*y*g⁻¹ = x := by
  let A : Sylow p H := Classical.arbitrary _
  have no : ¬ p ∣ (A.map H.subtype).index := by
    rw [index_map_subtype]
    exact hp.out.not_dvd_mul A.not_dvd_index h
  let B := (A.isPGroup.map H.subtype).toSylow no
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq S B P
  refine ⟨g,?_⟩
  rw [← hg,Sylow.coe_subgroup_smul,Subgroup.pointwise_smul_def]
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,map_subtype_le _ hy,rfl⟩

theorem align {k : ℕ} (P : Sylow 2 S) (Q : Sylow 3 S) (w : Fin k → S)
    (sp : Spans P Q w) : Relative S (k+1) := by
  intro H h2 h3
  obtain ⟨g,hg⟩ := copySylow H h2 P
  obtain ⟨h,hh⟩ := copySylow H h3 Q
  let f := (MulAut.conj g⁻¹).toMonoidHom
  refine ⟨k+1,Fin.cons (g⁻¹*h) (fun i => f (w i)),le_rfl,?_⟩
  intro T u l
  have z : g⁻¹*h ∈ T := l 0
  have t : T.comap f = ⊤ := by
    apply sp
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := hg x hx
      change g⁻¹*(g*y*g⁻¹)*(g⁻¹)⁻¹ ∈ T
      convert u hy using 1
      group
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := hh x hx
      change g⁻¹*(h*y*h⁻¹)*(g⁻¹)⁻¹ ∈ T
      convert T.mul_mem (T.mul_mem z (u hy)) (T.inv_mem z) using 1
      group
    · intro i
      change f (w i) ∈ T
      simpa using l i.succ
  have sur : Function.Surjective f := (MulAut.conj g⁻¹).surjective
  rw [← map_comap_eq_self_of_surjective sur T,t,Subgroup.map_top,MonoidHom.range_eq_top.mpr sur]

def JoinSmall (a : ℕ) (S : Type u) [Group S] :=
  ∃ (P : Sylow 2 S) (Q : Sylow 3 S) (p q : ℕ),
    p.Prime ∧ p ∣ Nat.card S ∧ q ∈ support6 (Nat.card S) ∧
    ((P : Subgroup S) ⊔ Q).index <
      p ^ cost a (Nat.log 2 (q ^ (Nat.card S).factorization q))

lemma joinFunds [IsSimpleGroup S] (h : JoinSmall a S) : Funded (cost a) S := by
  obtain ⟨P,Q,p,q,pr,pd,hq,small⟩ := h
  obtain ⟨qp,_,_,cp⟩ := info6 hq
  let e := (Nat.card S).factorization q
  let b := Nat.log 2 (q^e)
  have ch : Chief (⊤ : Subgroup S) := ⟨top_ne_bot,fun K _ ne _ =>
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left ne).ge⟩
  have fact : Fact p.Prime := ⟨pr⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := (⊤ : Subgroup S)) p
    (by rwa [card_top])
  let J := (P : Subgroup S) ⊔ Q
  obtain ⟨k,w,d,_,g⟩ := chiefComplete ⊤ ch x hx J (sup_top_eq J)
  have le : k < cost a b := (Nat.pow_lt_pow_iff_right pr.one_lt).mp (d.size.trans_lt small)
  have cover : Relative S (k+1) :=
    align P Q w (fun T u v => g T (sup_le u v))
  refine ⟨q,e,b,qp,cp,Nat.ordProj_dvd _ _,Nat.pow_log_le_self _ (Nat.ordProj_pos _ _).ne',?_⟩
  intro H h2 h3
  obtain ⟨r,f,hr,gen⟩ := cover H h2 h3
  exact ⟨r,f,hr.trans le,gen⟩

def Obstruction (a : ℕ) (S : Type u) [Group S] : Prop := Hard a S ∧ ¬ JoinSmall a S

def Residual : Prop :=
  ∃ a : ℕ, ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    Obstruction a S → Funded (cost a) S

def JoinBound : Prop :=
  ∃ a : ℕ, ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
    Hard a S → JoinSmall a S

theorem residual_of_join (h : JoinBound.{u}) : Residual.{u} := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun S _ _ _ bad => (bad.2 (h S bad.1)).elim⟩

theorem getRest (h : Residual.{u}) : ∃ a : ℕ, Rest.{u} a := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,?_⟩
  intro S _ _ _ bad
  by_cases j : JoinSmall a S
  · exact joinFunds j
  exact h S ⟨bad,j⟩
end PaperII.Power.Flex
