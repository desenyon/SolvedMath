module
public import E.Below

@[expose] public section
noncomputable section
namespace Expo
open Finset Real Filter
open scoped Classical Topology

theorem threshold (q : ℕ) [Fact q.Prime] (odd : 2 < q) :
    (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ w : Fin n → Fin n → ZMod q → ℝ,
      (∀ i j x, 0 ≤ w i j x) → (∀ i j, ∑ x, w i j x = 1) →
      (∀ i j x, w i j x ≤ 1-(1+ε)*log n/n) → ∀ z : ZMod q,
      |(∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, w i j (X i j)) *
        (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
         1/q| < δ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, (1+ε)*log n ≤ n * min (p n) (1-p n)) →
      ∀ z : ℕ → ZMod q, Tendsto (fun n => law (ZMod q) n (p n) (z n)) atTop (𝓝 (1/q))) ∧
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → Tendsto (fun n : ℕ => log n - n*p n) atTop atTop →
      Tendsto (fun n => law (ZMod q) n (p n) 0) atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, n*p n ≤ (1-ε)*log n) →
      Tendsto (fun n => law (ZMod q) n (p n) 0) atTop (𝓝 1)) := by
  refine ⟨fun _ => matrix_near q odd,fun _ => above q odd,below _,?_⟩
  intro ε he p hp a
  apply below _ p hp
  rw [tendsto_atTop]
  intro b
  have z := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop he
  filter_upwards [z.eventually (eventually_ge_atTop b), a] with n h j
  change b ≤ ε*log n at h
  linarith only [h,j]
