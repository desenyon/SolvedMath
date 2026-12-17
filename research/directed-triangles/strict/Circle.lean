import Threshold

/-! A cell of weight k is replaced by a circular graph of order 3k.
The forward distances are exactly 1 through k-1. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section

def Step (k i j : ℕ) : Prop :=
  (i < j ∧ j < i+k) ∨ (i < 3*k+j ∧ 3*k+j < i+k)

theorem step_asymm {k i j : ℕ} (h : Step k i j) : ¬Step k j i := by
  unfold Step at *
  omega

theorem step_free {k i j t : ℕ} (h : Step k i j) (e : Step k j t) : ¬Step k t i := by
  unfold Step at *
  omega

theorem step_count {k : ℕ} (i : Fin (3*k)) :
    ∃ S : Finset (Fin (3*k)), S.card = k-1 ∧ ∀ j ∈ S, Step k i.val j.val := by
  classical
  let f (a : Fin (k-1)) : Fin (3*k) :=
    ⟨if i.val + a.val + 1 < 3*k then i.val + a.val + 1 else i.val+a.val+1-3*k,by
      split <;> omega⟩
  have inj : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have := congrArg Fin.val he
    simp only [f] at this
    split_ifs at this <;> omega
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro j hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hj
  simp only [Step,f]
  split <;> omega

variable {V : Type} {r : V → V → Prop} {w : V → ℕ}

abbrev Copies (w : V → ℕ) := (v : V) × Fin (3*w v)

def copiesRel (r : V → V → Prop) (w : V → ℕ) (a b : Copies w) :=
  r a.1 b.1 ∨ (a.1 = b.1 ∧ Step (w a.1) a.2.val b.2.val)

theorem copies_oriented (hr : IsOriented r) : IsOriented (copiesRel r w) := by
  apply IsOriented.of_asymmetric
  intro a b hab hba
  rcases hab with e|⟨he,k⟩ <;> rcases hba with f|⟨hf,l⟩
  · exact hr.asymmetric e f
  · exact different hr e hf.symm
  · exact different hr f he.symm
  conv at l => arg 1; rw [hf]
  exact step_asymm k l

theorem copies_free (hr : IsOriented r) (ht : ¬HasTriangle r) :
    ¬HasTriangle (copiesRel r w) := by
  rintro ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,e,f,g⟩
  simp only [copiesRel] at e f g
  rcases e with e|⟨rfl,e⟩ <;> rcases f with f|⟨rfl,f⟩
  · exact g.elim (fun z => ht ⟨a,b,c,e,f,z⟩) (fun z => apart hr e f z.1.symm)
  · exact g.elim (hr.asymmetric e) (fun z => different hr e z.1.symm)
  · exact g.elim (hr.asymmetric f) (fun z => different hr f z.1.symm)
  exact g.elim (hr.loopless _) (fun z => step_free e f z.2)

end
end Triangle.Strict
