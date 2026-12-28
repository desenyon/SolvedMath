module
public import SharpOrder

@[expose] public section
noncomputable section
namespace Independent
open Finset
open scoped Classical

theorem sharp_order (F : Type) [Field F] [Fintype F] (odd : (2:F) ≠ 0) :
    let q : ℝ := Fintype.card F
    let B := fun (n m : ℕ) =>
      ((univ.filter (fun X : Matrix (Fin n) (Fin m) F => ∀ r : Fin m ↪ Fin n,
        (∑ σ : Equiv.Perm (Fin m), ∏ i, X (r i) (σ i)) = 0)).card:ℝ) / q^(n*m)
    let P := fun (n : ℕ) (a : F) =>
      ((univ.filter (fun X : Matrix (Fin n) (Fin n) F =>
        (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = a)).card:ℝ) / q^(n^2)
    ∃ C : ℝ, 0<C ∧
      (∀ n m : ℕ, m<n →
        (m:ℝ)/(2*q^n) ≤ B n m ∧ B n m ≤ C*m/q^n) ∧
      (∀ n : ℕ, 2≤n → ∀ a : F,
        (n:ℝ)/(4*q*q^n) ≤ |P n a - 1/q| ∧ |P n a - 1/q| ≤ C*n/q^n) := by
  intro q B P
  have b (n m) : B n m = Expo.beta F n m := by
    rw [Expo.rect_count]
    have v (X : Matrix (Fin n) (Fin m) F) (r : Fin m ↪ Fin n) :
        (∑ σ : Equiv.Perm (Fin m), ∏ i, X (r i) (σ i)) = (X.submatrix r id).permanent :=
      Matrix.permanent_transpose (X.submatrix r id)
    simp only [B,v]
    rfl
  have p (n) (a : F) : P n a = Expo.law n a := by
    rw [Expo.law_count]
    have v (X : Matrix (Fin n) (Fin n) F) :
        (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = X.permanent :=
      Matrix.permanent_transpose X
    simp only [P,v]
    rfl
  obtain ⟨C,h,u,t⟩ := Expo.uniform_order odd
  have hq : 0 < q := Expo.size_pos F
  refine ⟨C,h,?_,?_⟩
  · intro n m hm
    rw [b,div_mul_eq_div_div,div_le_iff₀ (pow_pos hq _),le_div_iff₀ (pow_pos hq _),
      mul_comm (Expo.beta _ _ _)]
    exact u n m hm
  intro n hn a
  rw [p,div_mul_eq_div_div,div_le_iff₀ (pow_pos hq _),le_div_iff₀ (pow_pos hq _),
    mul_comm |Expo.law n a - 1/q|]
  exact t n hn a
