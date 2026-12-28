module
public import F.Cone
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace Fixed
open Real Finset Ratios

theorem shift_log {l : ℕ} (hl : 0 < l) : 2*shift l ≤ 2 + log l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [shift]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let u := 1/(2*(n:ℝ)+1)
    have hu : 0 ≤ u := by unfold u; positivity
    have hv : u < 1 := by unfold u; rw [div_lt_one (by positivity)]; linarith
    have h := sum_range_le_log_div hu hv 1
    have he : (1+u)/(1-u) = ((n:ℝ)+1)/n := by
      rw [div_eq_div_iff (by linarith) hp.ne']
      unfold u; field_simp; ring
    rw [he,log_div (by positivity) hp.ne'] at h
    simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at h
    rw [shift,sum_range_succ,Nat.cast_succ]
    unfold shift at ih
    unfold u at h
    linarith

theorem cost_le {l : ℕ} (hl : 0 < l) : exp (cost l) ≤ exp 2 * (2 * l) := by
  rw [cost,exp_add,exp_log (by norm_num)]
  have hi := exp_le_exp.mpr (shift_log hl)
  rw [exp_add,exp_log (by positivity)] at hi
  linarith

variable {n l r : ℕ} {a : Fin n → Fin n → ℝ} {P : Mat (Fin n)}

theorem harmonic_bound (ha : BoundedAtTwo a) (hs : (∑ i, ∑ j ∈ univ.filter (i < ·), a i j) = -1)
    (hp : Normalized P) (hr : P.rank ≤ 2*l+2) :
    ratio a P ≤ 2 * exp (2 * ∑ j ∈ range l, 1 / (2*(j:ℝ)+1)) := by
  have hn : 0 < n := by
    by_contra! h; have : n = 0 := by omega
    subst n; norm_num at hs
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨y,x,hy,hx⟩ := halfspace hp hr
  have h := ha.test.bound ((exponent_sum _).trans hs) (Fintype.card_fin _) hy x
    (fun i j => P i j) hp.1 hx
  rw [product_eq _ hp]
  apply le_trans (exp_le_exp.mpr h)
  rw [cost,exp_add,exp_log (by norm_num),shift]

theorem rank_bound (ha : BoundedAtTwo a) (hs : (∑ i, ∑ j ∈ univ.filter (i < ·), a i j) = -1)
    (hp : Normalized P) (h : 3 ≤ r) (hr : P.rank ≤ r) :
    ratio a P ≤ exp 2 * ((r:ℝ)-1) := by
  let l := (r-1)/2
  have hl : 0 < l := by unfold l; omega
  have hk : P.rank ≤ 2*l+2 := by unfold l; omega
  have hu : 2*l+1 ≤ r := by unfold l; omega
  have he := harmonic_bound ha hs hp hk
  have ht := cost_le hl
  rw [cost,exp_add,exp_log (by norm_num),shift] at ht
  refine (he.trans ht).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [le_sub_iff_add_le]
  exact_mod_cast hu
