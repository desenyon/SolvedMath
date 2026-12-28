module
public import ZeroRank

@[expose] public section
noncomputable section
namespace Independent
open Matrix Equiv Finset Vanish

def witness (n r : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℚ,
    (∀ i j, A i j ^ 2 = 1) ∧
    (∑ π : Perm (Fin n), ∏ i, A i (π i)) = 0 ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun j i => A i j)) = r

theorem rows (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    (∑ π : Perm (Fin n), ∏ i, A i (π i)) = A.permanent :=
  permanent_transpose A

theorem exact_rank (n r : ℕ) : witness n r ↔ Possible n r := by
  unfold witness Possible Sign
  simp only [sq_eq_one_iff,rows,rank_eq_finrank_span_cols]
  rfl

theorem sharp :
    (∀ a R : ℕ, (∀ n q r : ℕ, 3 ≤ q → Odd q → n+1=2^a*q →
      R≤r → r≤n → witness n r) ↔ R ≥ 2^a+1) ∧
    (∀ a d n r : ℕ, n+1+2^a = 2^(a+d+2) → (witness n r ↔ 2^a+1 ≤ r ∧ r ≤ n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∃ A : Matrix (Fin n) (Fin n) ℚ, (∀ i j, A i j ^ 2 = 1) ∧
        (∑ π : Perm (Fin n), ∏ i, A i (π i)) = 0 ∧ A.det ≠ 0) ↔
      ∀ k : ℕ, n+1 ≠ 2^k)) := by
  refine ⟨?_,?_,?_⟩
  · intro a R
    change _ ↔ 2^a<R
    rw [← threshold]
    exact ⟨fun h q n r ho hq he h1 h2 => (exact_rank _ _).mp (h n q r hq ho he h1 h2),
      fun h n q r hq ho he h1 h2 => (exact_rank _ _).mpr (h q n r ho hq he h1 h2)⟩
  · intro a d n r hn
    exact (exact_rank n r).trans (one_gap a d n r hn)
  · intro n hn
    simp only [sq_eq_one_iff,rows]
    exact (nonsingular n hn).trans not_exists
