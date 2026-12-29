module
public import E.Obstruction

@[expose] public section
noncomputable section
namespace Expo
open Finset Real Filter
open scoped Classical Topology
variable {F : Type} [Field F] [Fintype F] {p g v : ℝ} {n : ℕ}

theorem spike_atom (F : Type) [Field F] [Fintype F] (n : ℕ) (h : 0 ≤ p) (u : p ≤ 1)
    (s : p ≤ 1/2) (t : v ≤ p) (i j : Fin (n+1)) :
    CeilLaw v (spike F n h u i j) := by
  intro x
  cases i using Fin.cases with
  | zero =>
    change 1/size F ≤ 1-v
    have q : 2 ≤ size F := by unfold size;exact_mod_cast Fintype.one_lt_card (α:=F)
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) q,t,s]
  | succ i =>
    simp only [spike,add_succ,coin]
    by_cases a : x=0
    · subst x
      simp
      linarith
    rw [no a,mul_zero,zero_add]
    linarith only [mul_le_of_le_one_right h (ind_le_one (x=1)),s,t]

theorem fixed_slack (t : 1 ≤ n) (s : p ≤ 1/2)
    (b : (n+1:ℝ)*p = log (n+1:ℝ)+g) (d : 2*(n+1:ℝ)*p^2 ≤ 1) :
    exp (-(n*(1-p)^(n+1))) ≤ exp (-(exp (-g-1)/2)) := by
  have y := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1-p by linarith))
  rw [log_inv] at y
  have e : (1-p)⁻¹ ≤ 1+p+2*p^2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg p)]
  have a : -(p+2*p^2) ≤ log (1-p) := by linarith
  have z : exp (-g-1) ≤ (n+1:ℝ)*(1-p)^(n+1) := by
    have q : -g-1 ≤ log (n+1:ℝ)+((n+1:ℕ):ℝ)*log (1-p) := by
      push_cast
      linarith only [b,d,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n:ℝ)+1)]
    apply (exp_le_exp.mpr q).trans_eq
    rw [exp_add,exp_nat_mul,exp_log (by positivity),exp_log (by linarith : 0 < 1-p)]
  have w : 1 ≤ (n:ℝ) := by exact_mod_cast t
  rw [exp_le_exp,neg_le_neg_iff]
  linarith only [z,mul_le_mul_of_nonneg_right w (pow_nonneg (show 0 ≤ 1-p by linarith) (n+1))]

theorem fixed_small (g : ℝ) (gp : 1 ≤ g) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ (log x+g)/x ∧ (log x+g)/x ≤ 1/2 ∧
      2*x*((log x+g)/x)^2 ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop g),
    (Data.logpow 2).eventually_le_const (by norm_num : (0:ℝ)<1/8)] with x hx l h
  rw [div_le_iff₀ hx] at h
  have t : 0 ≤ log x := by linarith
  have b : 0 < g := by linarith
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ hx]
    nlinarith
  field_simp
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ log x+g)
    (by linarith : log x+g ≤ 2*log x) 2]
