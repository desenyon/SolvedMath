module
public import SharpThreshold

@[expose] public section
noncomputable section
namespace Independent
open Finset Real Filter
open scoped Classical Topology

theorem sharp_threshold (q : ℕ) [Fact q.Prime] (odd : 2 < q) :
    let P := fun (n : ℕ) (p : ℝ) (z : ZMod q) =>
      ∑ G : Fin n → Fin n → Bool,
        (∏ i, ∏ j, if G i j then p else 1-p) *
          (if ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
            ∀ i, G (σ i) i = true)).card : ZMod q) = z then (1:ℝ) else 0)
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ w : Fin n → Fin n → ZMod q → ℝ,
      (∀ i j x, 0 ≤ w i j x) → (∀ i j, ∑ x, w i j x = 1) →
      (∀ i j x, w i j x ≤ 1-(1+ε)*log n/n) → ∀ z : ZMod q,
      |(∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, w i j (X i j)) *
        (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
         1/q| < δ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, (1+ε)*log n ≤ n * min (p n) (1-p n)) →
      ∀ z : ℕ → ZMod q, Tendsto (fun n => P n (p n) (z n)) atTop (𝓝 (1/q))) ∧
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → Tendsto (fun n : ℕ => log n - n*p n) atTop atTop →
      Tendsto (fun n => P n (p n) 0) atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, n*p n ≤ (1-ε)*log n) →
      Tendsto (fun n => P n (p n) 0) atTop (𝓝 1)) := by
  intro P
  have e : P = Expo.law (ZMod q) := by
    funext n p z
    unfold P Expo.law
    apply sum_congr rfl
    intro A _
    unfold Expo.weight Expo.ind Expo.matchCount
    split <;> simp_all only
  rw [e]
  exact Expo.threshold q odd
