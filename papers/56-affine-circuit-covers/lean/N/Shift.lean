module
public import N.Space

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical

variable {E K : Type} [Fintype E] [AddCommGroup E] [Field K]

def back (t : E) (B : Set E) : Set E := {x | t+x ∈ B}

omit [AddCommGroup E] in
theorem ones (S : Set E) : ∑ x, (if x ∈ S then 1 else 0 : ℕ) = S.ncard := by
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem average (S B : Set E) :
    ∑ t, (S ∩ back t B).ncard = S.ncard * B.ncard := by
  simp_rw [←ones]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S
  · simp only [mem_inter_iff,h,true_and,back,mem_ofPred_eq,ite_true,one_mul]
    exact Equiv.sum_comp (Equiv.addRight x) (fun y => if y ∈ B then 1 else (0 : ℕ))
  simp [h]

def Invariant (U : Submodule K (E → K)) :=
  ∀ (t : E) f, f ∈ U → (fun x => f (x-t)) ∈ U

variable {U : Submodule K (E → K)}

theorem translate (w : Invariant U) {B} (b : LinearIndepOn K (point U) B) (t : E) :
    LinearIndepOn K (point U) (back t B) := by
  rw [free] at b ⊢
  intro f hf s x
  have q (y) (h : y ∉ B) : f (y-t) = 0 := by
    apply s
    simp [back,h]
  simpa using b _ (w t f hf) q (t+x)

theorem half (w : Invariant U) (l : 2*finrank K U ≤ Fintype.card E) :
    ∃ X Y : Set E, (represented K (point U)).Indep X ∧
      (represented K (point U)).Indep Y ∧ X ∪ Y = univ := by
  simp only [linear_iff]
  apply color K
  obtain ⟨B,b,z⟩ := large_set U l
  intro S
  have a : S.ncard * B.ncard ≤ Fintype.card E * dim K (point U) S := by
    rw [←average]
    have g (t) : (S ∩ back t B).ncard ≤ dim K (point U) S := by
      rw [←dim_span ((translate w b t).mono (inter_subset_right (s := S)))]
      exact Submodule.finrank_mono (span_mono (image_mono inter_subset_left))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => g t)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card E from Fintype.card_pos)
  exact (Nat.mul_le_mul_left S.ncard z).trans (by nlinarith)
