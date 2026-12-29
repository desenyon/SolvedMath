module
public import Endpoint

@[expose] public section
noncomputable section
namespace Independent
open Finset Real Filter
open scoped Classical Topology

theorem endpoint (q : ℕ) [Fact q.Prime] (odd : 2 < q) :
    let P := fun (n : ℕ) (p : ℝ) (z : ZMod q) =>
      ∑ G : Fin n → Fin n → Bool,
        (∏ i, ∏ j, if G i j then p else 1-p) *
          (if ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
            ∀ i, G (σ i) i = true)).card : ZMod q) = z then (1:ℝ) else 0)
    (∀ α : ℕ → ℝ, (∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ w : Fin n → Fin n → ZMod q → ℝ,
      (∀ i j x, 0 ≤ w i j x) → (∀ i j, ∑ x, w i j x = 1) →
      (∀ i j x, w i j x ≤ 1-α n) → ∀ z : ZMod q,
      |(∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, w i j (X i j)) *
        (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
         1/q| < δ) ↔ Tendsto (fun n : ℕ => n*α n - log n) atTop atTop) ∧
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → (∀ n, p n ≤ 1) →
      Tendsto (fun n : ℕ => n * min (p n) (1-p n) - log n) atTop atTop →
      ∀ z : ℕ → ZMod q, Tendsto (fun n => P n (p n) (z n)) atTop (𝓝 (1/q))) ∧
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → (∀ n, p n ≤ 1) →
      Tendsto (fun n : ℕ => log n - n*p n) atTop atTop →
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
  refine ⟨?_, Expo.above q odd,fun p h _ => Expo.below (ZMod q) p h⟩
  intro α
  rw [← Expo.criterion q odd]
  constructor
  · intro h δ hd
    filter_upwards [h δ hd] with n H
    intro L b z
    rw [Expo.matrix_law]
    exact H (fun i j => (L i j).wt) (fun i j => (L i j).pos)
      (fun i j => (L i j).total) b z
  intro h δ hd
  filter_upwards [h δ hd] with n H
  intro w a b u z
  let L : Expo.Laws (ZMod q) n n := fun i j => ⟨w i j,a i j,b i j⟩
  have t := H L (fun i j => u i j) z
  rw [Expo.matrix_law] at t
  exact t
