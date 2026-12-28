module
public import Z.Anchor

@[expose] public section
noncomputable section
namespace Vanish
open Equiv Finset Matrix
variable {m k : ℕ} [NeZero m] {s : Fin m} {σ : Perm (Idx m k)}

theorem turn_entry (C : Mat (Low m k)) (h : Cut σ s)
    (hc : ∀ i j, C (turnLow s k i) (turnLow s k j) = C i j) (j : Idx m k) :
    frame C (turnRow s k (σ j)) (turnCol s k j) =
      colSign s j * (rowSign s (σ j) * frame C (σ j) j) := by
  cases e : σ j with
  | inl i =>
    change phase (i-shift s) (column (turnCol s k j)) =
      colSign s j * ((if i.val<s.val+1 then -1 else 1) * phase i (column j))
    rw [shift_eq]
    refine nonsingle_phase _ _ _ ?_
    intro u hu hs
    subst j
    have hx : bottom (σ (lone k u)) := h.2 _ hs
    unfold lone at hx
    rw [e] at hx
    exact hx.elim
  | inr i =>
    change C (turnLow s k i) (baseCol (turnCol s k j)) =
      colSign s j * (1 * C i (baseCol j))
    rw [base_turn,hc,one_mul]
    suffices colSign s j = 1 by rw [this,one_mul]
    rcases j with j|j|j|j
    · rfl
    · rfl
    · have hj : chosen σ j := by unfold chosen lone; rw [e]; trivial
      exact ite_eq_right (not_lt.mpr (h.1 _ hj))
    · rfl

def weight (C : Mat (Low m k)) (τ : Perm (Idx m k)) :=
  ∏ j, frame C (τ j) j

theorem turn_weight (C : Mat (Low m k)) (h : Cut σ s)
    (hc : ∀ i j, C (turnLow s k i) (turnLow s k j) = C i j) :
    weight C (shiftMatch s σ) = -weight C σ := by
  unfold weight
  rw [← Equiv.prod_comp (turnCol s k) (fun j => frame C (shiftMatch s σ j) j)]
  simp only [shift_apply,turn_entry C h hc,prod_mul_distrib,Equiv.prod_comp σ]
  rw [← mul_assoc,mul_comm (∏ i : Idx m k, colSign s i),overall, neg_one_mul]

theorem zero_perm (S : Finset ℕ) (P : Finset (Tail m k))
    (hp : ∀ s : Fin m, ∀ j, turnTail s k j ∈ P ↔ j ∈ P) :
    (frame (encode (core m S P))).permanent = 0 := by
  let C := encode (core m S P)
  let : Fintype (Perm (Idx m k)) := Equiv.instFintype
  let e : Perm (Perm (Idx m k)) :=
    Equiv.ofBijective successor (Finite.injective_iff_bijective.mp successor_inj)
  have he (σ : Perm (Idx m k)) : weight C (e σ) = -weight C σ :=
    turn_weight C (cut_anchor σ) (core_symm S P _ _ (hp _))
  change (∑ σ : Perm (Idx m k), weight C σ) = 0
  have hh := Equiv.sum_comp e (weight C)
  simp_rw [he,sum_neg_distrib] at hh
  linarith
