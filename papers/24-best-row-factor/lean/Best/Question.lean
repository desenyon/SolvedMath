module
public import Best.Classification

@[expose] public section
noncomputable section
namespace Best
open Finset Equiv Real

def Admissible (N : Factor) : Prop :=
  (∀ {r s} {b : Fin r → ℝ} {d : Fin s → ℝ}, (∀ i, 0 ≤ b i) → Pad b d → N r b = N s d) ∧
    ∀ n (A : Mat n), (∀ i j, 0 ≤ A i j) → perm A ≤ ∏ i, N n (A i)

theorem forced_nn {N : Factor} (h : Admissible N) (n : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) :
    0 ≤ N n b := by
  let one : Fin 1 → ℝ := fun _ => 1
  have h1 : 0 < N 1 one := by
    have he : perm (n:=1) (fun _ => one) = 1 := by
      simp [perm,weight,one]
    have hl := h.2 1 (fun _ => one) (fun _ _ => zero_le_one)
    rw [he,Fin.prod_univ_one] at hl
    exact one_pos.trans_le hl
  let d : Fin (n+1) → ℝ := Fin.cons 0 b
  have hd : Pad b d := by
    refine ⟨⟨Fin.succ,Fin.succ_injective n⟩,fun i => ?_,fun j => ?_⟩
    · exact Fin.cons_succ _ _ _
    · refine Fin.cases ?_ (fun i _ => ⟨i,rfl⟩) j
      simp [d]
  let e : Fin (n+1) → ℝ := fun j => if j = 0 then 1 else 0
  have he : Pad one e := by
    refine ⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,?_,?_⟩
    · intro i; change e 0 = 1; simp [e]
    · intro j hj
      by_cases hz : j = 0
      · exact ⟨0,hz.symm⟩
      simp [e,hz] at hj
  let A : Mat (n+1) := Fin.cons d (fun _ => e)
  have hn : ∀ i j, 0 ≤ A i j := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [A,d]
      · intro t; simpa [A,d] using hb t
    · intro t j; simp [A,e]; split <;> norm_num
  have hp : 0 ≤ perm A :=
    sum_nonneg fun σ _ => prod_nonneg fun i _ => hn i (σ i)
  have hh := hp.trans (h.2 _ A hn)
  rw [Fin.prod_univ_succ] at hh
  simp only [A,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin] at hh
  rw [←h.1 hb hd,←h.1 (fun _ => zero_le_one) he] at hh
  exact nonneg_of_mul_nonneg_left hh (pow_pos h1 n)

theorem valid_iff (N : Factor) : Valid N ↔ Admissible N :=
  ⟨fun h => h.2,fun h => ⟨forced_nn h,h⟩⟩

theorem best_row_factor (n : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∀ N : Factor, Admissible N → nguyen b ≤ N n b) ↔
      (active b).card ≤ 2 ∨ ∀ i ∈ active b, ∀ j ∈ active b, b i = b j := by
  rw [show (∀ N : Factor, Admissible N → nguyen b ≤ N n b) ↔
      ¬(∃ N : Factor, Valid N ∧ N n b < nguyen b) from by
        simp only [valid_iff,not_exists,not_and,not_lt]]
  rw [question5 hb]
  unfold unequal
  push Not
  by_cases h : 3 ≤ (active b).card
  · simp [h,show ¬(active b).card ≤ 2 by omega]
  · simp [h,show (active b).card ≤ 2 by omega]
end Best
