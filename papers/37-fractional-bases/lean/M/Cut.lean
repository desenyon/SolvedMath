module
public import M.Cross

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Sum

theorem pairing {K : Type} (p q : K → Prop) [DecidablePred p] [DecidablePred q]
    (dis : ∀ i, p i → ¬q i) (e : Subtype p ≃ Subtype q) :
    ∃ r : Perm K, (∀ i, r (r i) = i) ∧ (∀ i, p i → q (r i)) ∧ (∀ i, q i → p (r i)) ∧
      (∀ i, ¬p i → ¬q i → r i = i) := by
  let f := fun i => if h : p i then (e ⟨i,h⟩).val
      else if g : q i then (e.symm ⟨i,g⟩).val else i
  have a (i) (h : p i) : f i = (e ⟨i,h⟩).val := dite_eq_left h
  have b (i) (h : q i) : f i = (e.symm ⟨i,h⟩).val := by
    have t : ¬p i := fun z => dis i z h
    unfold f; rw [dite_eq_right t,dite_eq_left h]
  have c (i) (h : ¬p i) (g : ¬q i) : f i = i := by simp [f,h,g]
  have d (i) : f (f i) = i := by
    by_cases h : p i
    · rw [a i h,b _ (e ⟨i,h⟩).property]
      simp
    by_cases g : q i
    · rw [b i g,a _ (e.symm ⟨i,g⟩).property]
      simp
    rw [c i h g,c i h g]
  refine ⟨⟨f,f,d,d⟩,d,?_,?_,c⟩
  · intro i h
    change q (f i)
    rw [a i h]; exact (e _).property
  · intro i h
    change p (f i)
    rw [b i h]; exact (e.symm _).property

variable {I J : Type} [Fintype I] [Fintype J]

theorem cut (σ : Perm (I ⊕ J)) :
    ∃ τ : Perm (I ⊕ J), Cross τ ∧ ∀ i, (τ (σ i)).isLeft = i.isLeft := by
  let p := fun i : I ⊕ J => i.isLeft = true ∧ (σ.symm i).isLeft = false
  let q := fun i : I ⊕ J => i.isLeft = false ∧ (σ.symm i).isLeft = true
  have dis (i : I ⊕ J) (h : p i) : ¬q i := fun g => Bool.noConfusion (h.1.symm.trans g.1)
  have hc : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by
    let v := fun i : I ⊕ J => if i.isLeft then (1:ℕ) else 0
    have he : (∑ i, ((if p i then (1:ℕ) else 0) + v (σ.symm i))) =
        ∑ i, ((if q i then (1:ℕ) else 0) + v i) := by
      apply sum_congr rfl
      intro i _
      rcases Bool.eq_false_or_eq_true i.isLeft with h|h <;>
        rcases Bool.eq_false_or_eq_true (σ.symm i).isLeft with g|g <;> simp only [p,q,v,h,g] <;> decide
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ.symm v,sum_boole p,sum_boole q] at he
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Nat.cast_id] using (Nat.add_right_cancel he)
  obtain ⟨τ,d,a,b,c⟩ := pairing p q dis (Fintype.equivOfCardEq hc)
  have he (i : I ⊕ J) : (τ i).isLeft = (σ.symm i).isLeft := by
    by_cases h : p i
    · exact (a _ h).1.trans h.2.symm
    by_cases g : q i
    · exact (b _ g).1.trans g.2.symm
    rw [c _ h g]
    unfold p at h
    unfold q at g
    cases e : i.isLeft <;> cases f : (σ.symm i).isLeft <;> simp_all only [and_self,not_true_eq_false]
  refine ⟨τ,⟨d,?_⟩,fun i => by rw [he,symm_apply_apply]⟩
  intro i h
  rw [he] at h
  apply c
  · simp [p,h]
  · simp [q,h]

end Modulus
