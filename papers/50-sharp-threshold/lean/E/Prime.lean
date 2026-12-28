module
public import E.Empty

@[expose] public section
noncomputable section
namespace Expo
open Real Filter Data Finset
open scoped Classical Topology

variable (q : ℕ) [Fact q.Prime] {ε : ℝ}

theorem near (odd : 2 < q) (pos : 0 < ε) (δ : ℝ) (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : Laws (ZMod q) n n,
      (∀ j i, CeilLaw ((1+ε)*log n/n) (L j i)) →
      ∀ z, |pr (entries L) (fun X => pm X = z) - 1/q| < δ := by
  obtain ⟨c,cp,cu,g⟩ := arc_exists q
  let e := min (1/1000) (ε/200)
  have p : 0 < e := lt_min (by norm_num) (by positivity)
  have u : e ≤ 1/1000 := min_le_left _ _
  have h : (1+e)*(1+100*e) ≤ 1+ε := by
    have h : e ≤ ε/200 := min_le_right _ _
    nlinarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (in_range p u cp cu),
    tendsto_natCast_atTop_atTop.eventually ((tend_err p u cp).eventually_lt_const d),
    eventually_gt_atTop 1] with n hr he hn
  have a : 1 < (n:ℝ) := by exact_mod_cast hn
  have x : (model e c n).temp ≤ (1+ε)*log n/n := by
    simp only [temp,model,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (log_pos a).le)
      (Nat.cast_nonneg _)
  intro L b z
  have t := result hr.1 hr.2 (prime_odd q odd) g rfl (L:=L)
    (fun i j y => (b i j y).trans (by linarith only [x])) z
  rw [show size (ZMod q) = (q:ℝ) by simp [size,ZMod.card]] at t
  exact t.trans_lt he

theorem matrix_near (odd : 2 < q) (pos : 0 < ε) (δ : ℝ) (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Fin n → Fin n → ZMod q → ℝ,
      (∀ i j x, 0 ≤ w i j x) → (∀ i j, ∑ x, w i j x = 1) →
      (∀ i j x, w i j x ≤ 1-(1+ε)*log n/n) → ∀ z : ZMod q,
      |(∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, w i j (X i j)) *
        (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)) -
         1/q| < δ := by
  filter_upwards [near q odd pos δ d] with n h
  intro w a b u z
  let L : Laws (ZMod q) n n := fun i j => ⟨w i j,a i j,b i j⟩
  have eq : pr (entries L) (fun A => pm A = z) =
      ∑ X : Matrix (Fin n) (Fin n) (ZMod q), (∏ i, ∏ j, w i j (X i j)) *
      (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0) := by
    apply Fintype.sum_equiv Matrix.of
    intro X
    have y : (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = pm X :=
      Matrix.permanent_transpose (Matrix.of X)
    simp only [Matrix.of_apply,y]
    by_cases hz : pm X = z
    · rw [yes hz,ite_eq_left hz];rfl
    rw [no hz,ite_eq_right hz];rfl
  rw [← eq]
  exact h L (fun i j x => u i j x) z

theorem above (odd : 2 < q) (pos : 0 < ε) (p : ℕ → ℝ)
    (g : ∀ᶠ n : ℕ in atTop, (1+ε)*log n ≤ n * min (p n) (1-p n))
    (z : ℕ → ZMod q) :
    Tendsto (fun n => law (ZMod q) n (p n) (z n)) atTop (𝓝 (1/q)) := by
  rw [Metric.tendsto_nhds]
  intro δ d
  filter_upwards [near q odd pos δ d,g,eventually_gt_atTop 1] with n h a hn
  have r : 1 < (n:ℝ) := by exact_mod_cast hn
  have t := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr
    (a.trans_eq (mul_comm _ _))
  obtain ⟨x,y⟩ := le_min_iff.mp t
  have b : 0 ≤ (1+ε)*log n/n := by have := log_pos r; positivity
  have lo := b.trans x
  have hi : p n ≤ 1 := by linarith
  rw [Real.dist_eq,graph_law lo hi]
  apply h
  intro i j s
  change (coin (ZMod q) _ lo hi).wt s ≤ _
  simp only [coin]
  by_cases u : s=0
  · rw [yes u,no (show s≠1 by simp [u])]
    linarith
  rw [no u]
  by_cases w : s=1
  · rw [yes w];linarith
  rw [no w]
  linarith
