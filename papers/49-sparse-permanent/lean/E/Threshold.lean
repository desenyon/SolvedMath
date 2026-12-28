module
public import E.Empty

@[expose] public section
noncomputable section
namespace Expo
open Real Filter
open scoped Classical Topology

variable (q : ℕ) [Fact q.Prime] {p : ℕ → ℝ}

theorem below (F : Type) [Field F] [Fintype F] (h : ∀ n, 0 ≤ p n)
    (b : ∀ᶠ n : ℕ in atTop, n*p n ≤ log n/4) :
    Tendsto (fun n => law F n (p n) 0) atTop (𝓝 1) := by
  have t := tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ)<2))
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [t.eventually (eventually_gt_atTop (-log ε)),b,eventually_ge_atTop 1] with n u v w
  change -log ε < exp (log n/2) at u
  rw [Real.dist_eq]
  apply (few_bound F n (by exact_mod_cast w) (h n) v).trans_lt
  rw [← lt_log_iff_exp_lt he]
  linarith

theorem prime_odd (a : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro e
  have w := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
  exact (not_le.mpr a) (Nat.le_of_dvd (by omega) w)

theorem coin_error (a : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 < n → ∀ p : ℝ, 0 < p → p < 1 → ∀ z : ZMod q,
      |law (ZMod q) n p z - 1/q| ≤ C * (1+log n)/(n * min p (1-p)) := by
  obtain ⟨c,hc,le,w⟩ := coin_gap q
  refine ⟨8192/c,by positivity,?_⟩
  intro n hn p h u z
  obtain ⟨M,e,good⟩ := coin_ok q h u hc le w
  have lawEq := graph_law (n:=n) h.le u.le z
  have x := uniformity M (prime_odd q a) hn (graphLaw _ n h.le u.le) (fun _ _ => good) z
  rw [← lawEq,size,ZMod.card,e] at x
  apply x.trans_eq
  have s := lt_min h (sub_pos.mpr u)
  have v : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  field_simp

theorem above (a : 2 < q) (g :
    ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, D * log n < n * min (p n) (1-p n))
    (z : ℕ → ZMod q) :
    Tendsto (fun n => law (ZMod q) n (p n) (z n)) atTop (𝓝 (1/q)) := by
  obtain ⟨C,c,b⟩ := coin_error q a
  rw [Metric.tendsto_nhds]
  intro ε he
  have d : 0 < 2*C/ε := by positivity
  filter_upwards [g _ d,eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n r s t
  change 1 ≤ log n at t
  have f : 0 < n * min (p n) (1-p n) := lt_trans (mul_pos d (by linarith)) r
  have h := pos_of_mul_pos_right f (Nat.cast_nonneg n)
  obtain ⟨u,v⟩ := lt_min_iff.mp h
  rw [Real.dist_eq]
  apply (b n s _ u (by linarith) (z n)).trans_lt
  rw [div_lt_iff₀ f]
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at r
  nlinarith
