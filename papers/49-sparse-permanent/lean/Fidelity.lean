module
public import SparsePermanent

@[expose] public section
noncomputable section
namespace Independent
open Finset Real Filter
open scoped Classical Topology

theorem sparse_permanent :
    (∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 →
      ∀ n : ℕ, 1 < n → ∀ w : Fin n → Fin n → F → ℝ,
      (∀ i j x, 0 ≤ w i j x) → (∀ i j, ∑ x, w i j x = 1) →
      ∀ t : ℝ, 0<t → t≤1 → (∀ i j x, w i j x ≤ 1-t) →
      (∀ i j, ∀ χ : AddChar F ℂ, χ ≠ 0 → ‖∑ x, (w i j x : ℂ) * χ x‖ ≤ 1-t) →
      ∀ z : F,
        |(∑ X : Matrix (Fin n) (Fin n) F, (∏ i, ∏ j, w i j (X i j)) *
         (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
          1 / (Fintype.card F : ℝ)| ≤ 8192 * (1 + log n) / (t*n)) ∧
    (∀ (q : ℕ) [Fact q.Prime], 2 < q →
      let P := fun (n : ℕ) (p : ℝ) (z : ZMod q) =>
        ∑ G : Fin n → Fin n → Bool,
          (∏ i, ∏ j, if G i j then p else 1-p) *
            (if ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
              ∀ i, G (σ i) i = true)).card : ZMod q) = z then (1:ℝ) else 0)
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 < n → ∀ p : ℝ, 0 < p → p < 1 → ∀ z,
        |P n p z - 1/q| ≤ C * (1+log n)/(n * min p (1-p))) ∧
      (∀ n : ℕ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 1 - P n p 0 ≤ exp (-(n*(1-p)^n))) ∧
      (∀ p : ℕ → ℝ, (∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop,
        D * log n < n * min (p n) (1-p n)) → ∀ z : ℕ → ZMod q,
        Tendsto (fun n => P n (p n) (z n)) atTop (𝓝 (1/q))) ∧
      (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → (∀ᶠ n : ℕ in atTop, n*p n ≤ log n/4) →
        Tendsto (fun n => P n (p n) 0) atTop (𝓝 1))) := by
  constructor
  · intro F _ _ odd
    exact Expo.estimate odd
  intro q _ a P
  have e : P = Expo.law (ZMod q) := by
    funext n p z
    unfold P Expo.law
    apply sum_congr rfl
    intro A _
    unfold Expo.weight Expo.ind Expo.matchCount
    split <;> simp_all only
  rw [e]
  exact Expo.threshold q a
