module
public import E.Below

@[expose] public section
noncomputable section
namespace Expo
open Real Filter Finset
open scoped Classical Topology

theorem criterion (q : ℕ) [Fact q.Prime] (odd : 2 < q) (α : ℕ → ℝ) :
    Universal q α ↔ Tendsto (fun n : ℕ => n*α n - log n) atTop atTop :=
  ⟨lower q odd α,upper q odd α⟩

theorem matrix_law (q n : ℕ) [Fact q.Prime] (L : Laws (ZMod q) n n) (z : ZMod q) :
    pr (entries L) (fun A => pm A = z) =
      ∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, (L i j).wt (X i j)) *
      (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv Matrix.of
    intro X
    have y : (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = pm X :=
      Matrix.permanent_transpose (Matrix.of X)
    simp only [Matrix.of_apply,y]
    by_cases hz : pm X = z
    · rw [yes hz,ite_eq_left hz];rfl
    rw [no hz,ite_eq_right hz];rfl

theorem above (q : ℕ) [Fact q.Prime] (odd : 2 < q) (p : ℕ → ℝ)
    (lo : ∀ n, 0 ≤ p n) (hi : ∀ n, p n ≤ 1)
    (g : Tendsto (fun n : ℕ => n * min (p n) (1-p n) - log n) atTop atTop)
    (z : ℕ → ZMod q) :
    Tendsto (fun n => law (ZMod q) n (p n) (z n)) atTop (𝓝 (1/q)) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  filter_upwards [upper q odd _ g δ d] with n h
  rw [Real.dist_eq,graph_law (lo n) (hi n)]
  apply h
  intro i j s
  have a := min_le_left (p n) (1-p n)
  have b := min_le_right (p n) (1-p n)
  change (coin (ZMod q) _ (lo n) (hi n)).wt s ≤ _
  simp only [coin]
  by_cases u : s=0
  · rw [yes u,no (show s≠1 by simp [u])]
    linarith
  rw [no u]
  by_cases w : s=1
  · rw [yes w];linarith
  rw [no w]
  linarith [hi n]
