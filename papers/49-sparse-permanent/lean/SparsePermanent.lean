module
public import E.Threshold

@[expose] public section
noncomputable section
namespace Expo
open Finset Real Filter
open scoped Classical Topology
variable {F : Type} [Field F] [Fintype F]

theorem estimate (odd : (2:F) ≠ 0) (n : ℕ) (hn : 1 < n)
    (w : Fin n → Fin n → F → ℝ)
    (hnn : ∀ i j x, 0 ≤ w i j x) (ht : ∀ i j, ∑ x, w i j x = 1) (t : ℝ)
    (p : 0<t) (u : t≤1) (h : ∀ i j x, w i j x ≤ 1-t)
    (g : ∀ i j, ∀ χ : AddChar F ℂ, χ ≠ 0 → ‖∑ x, (w i j x : ℂ) * χ x‖ ≤ 1-t) (z : F) :
    |(∑ X : Matrix (Fin n) (Fin n) F, (∏ i, ∏ j, w i j (X i j)) *
      (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
      1 / (Fintype.card F : ℝ)| ≤ 8192 * (1 + log n) / (t*n) := by
  let M : Mix F := ⟨t,p,u⟩
  let L : Laws F n n := fun i j => ⟨w i j,hnn i j,ht i j⟩
  have e : Valid M L := fun i j => ⟨h i j,g i j⟩
  have v := uniformity M odd hn L e z
  have eq : pr (entries L) (fun A => pm A = z) =
      ∑ X : Matrix (Fin n) (Fin n) F, (∏ i, ∏ j, w i j (X i j)) *
      (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv Matrix.of
    intro A
    have a : (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) = pm A :=
      Matrix.permanent_transpose (Matrix.of A)
    simp only [Matrix.of_apply,a]
    rfl
  rw [← eq]
  exact v

theorem threshold (q : ℕ) [Fact q.Prime] (a : 2 < q) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 < n → ∀ p : ℝ, 0 < p → p < 1 → ∀ z : ZMod q,
      |law (ZMod q) n p z - 1/q| ≤ C * (1+log n)/(n * min p (1-p))) ∧
    (∀ n : ℕ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      1 - law (ZMod q) n p 0 ≤ exp (-(n*(1-p)^n))) ∧
    (∀ p : ℕ → ℝ, (∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop,
      D * log n < n * min (p n) (1-p n)) → ∀ z : ℕ → ZMod q,
      Tendsto (fun n => law (ZMod q) n (p n) (z n)) atTop (𝓝 (1/q))) ∧
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → (∀ᶠ n : ℕ in atTop, n*p n ≤ log n/4) →
      Tendsto (fun n => law (ZMod q) n (p n) 0) atTop (𝓝 1)) :=
  ⟨coin_error q a,fun n _ => nonzero_cost (ZMod q) n,fun _ => above q a,fun _ => below _⟩
