module
public import P.BothSides
public import E.Limit

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real
open scoped Classical Topology
variable {p : ℕ → ℝ} {c : ℝ}

def Window (p : ℕ → ℝ) (c : ℝ) :=
  (∀ n, 0 ≤ p n) ∧ (∀ n, p n ≤ 1) ∧
    Tendsto (fun n : ℕ => n*p n-log n) atTop (𝓝 c)

theorem Window.max (h : Window p c) :
    ∀ᶠ n : ℕ in atTop, n*p n ≤ 2*log n := by
  filter_upwards [h.2.2.eventually_le_const (show c < c+1 by linarith),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (c+1))] with n a b
  change c+1 ≤ log n at b
  linarith

theorem Window.small (h : Window p c) : Tendsto p atTop (𝓝 0) := by
  have l := ((Data.logpow 1).comp tendsto_natCast_atTop_atTop).const_mul 2
  simp only [Function.comp_apply,pow_one,mul_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall h.1)
  filter_upwards [h.max,eventually_gt_atTop 0] with n a b
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast b : (0:ℝ)<n)]
  linarith

theorem Window.square (h : Window p c) :
    Tendsto (fun n : ℕ => n*(p n)^2) atTop (𝓝 0) := by
  have l := ((Data.logpow 2).comp tendsto_natCast_atTop_atTop).const_mul 4
  simp only [Function.comp_apply,mul_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [h.max,eventually_gt_atTop 0] with n a b
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast b : (0:ℝ)<n)]
  linarith only [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (h.1 n)) a 2]

theorem gap_bounds {t : ℝ} (_h : 0 ≤ t) (u : t ≤ 1/2) :
    t ≤ gap t ∧ gap t ≤ t+2*t^2 := by
  have w : 0 < 1-t := by linarith
  have a := log_le_sub_one_of_pos w
  have b := log_le_sub_one_of_pos (inv_pos.mpr w)
  rw [log_inv] at b
  have d : (1-t)⁻¹ ≤ 1+t+2*t^2 := by
    rw [inv_le_iff_one_le_mul₀ w]
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg t)]
  unfold gap
  constructor <;> linarith

theorem Window.adjust (h : Window p c) :
    Tendsto (fun n : ℕ => n*gap (p n) - log n) atTop (𝓝 c) := by
  have l := h.2.2.add (h.square.const_mul 2)
  rw [mul_zero,_root_.add_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h.2.2 l <;>
    filter_upwards [h.small.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n a
  · linarith only [mul_le_mul_of_nonneg_left (gap_bounds (h.1 n) a).1 (Nat.cast_nonneg n)]
  · linarith only [mul_le_mul_of_nonneg_left (gap_bounds (h.1 n) a).2 (Nat.cast_nonneg n)]

theorem Window.isolated (h : Window p c) :
    Tendsto (fun n : ℕ => n*(1-p n)^n) atTop (𝓝 (exp (-c))) := by
  apply ((Real.continuous_exp.tendsto _).comp h.adjust.neg).congr'
  filter_upwards [h.small.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with n a b
  have y : 0 < (n:ℝ) := by exact_mod_cast b
  simp only [gap,Function.comp_apply]
  rw [neg_sub,exp_sub,exp_log y,mul_neg,exp_neg,exp_nat_mul,exp_log (by linarith : 0<1-p n)]
  simp [div_eq_mul_inv]

theorem poisson_limit {t : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun n : ℕ => n*t n) atTop (𝓝 a))
    (q : ∀ n, 0 ≤ t n) : Tendsto (fun n : ℕ => (1-t n)^n) atTop (𝓝 (exp (-a))) := by
  have y : Tendsto t atTop (𝓝 0) := by
    have u := h.div_atTop tendsto_natCast_atTop_atTop
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n b
    exact mul_div_cancel_left₀ (t n) (by exact_mod_cast b.ne' : (n:ℝ) ≠ 0)
  have r := h.add ((h.mul y).const_mul 2)
  rw [mul_zero,mul_zero,_root_.add_zero] at r
  have g : Tendsto (fun n : ℕ => n*gap (t n)) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h r <;>
      filter_upwards [y.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n b
    · exact mul_le_mul_of_nonneg_left (gap_bounds (q n) b).1 (Nat.cast_nonneg n)
    · linarith only [mul_le_mul_of_nonneg_left (gap_bounds (q n) b).2 (Nat.cast_nonneg n)]
  apply ((Real.continuous_exp.tendsto _).comp g.neg).congr'
  filter_upwards [y.eventually_lt_const zero_lt_one] with n b
  simp only [Function.comp_apply,gap,mul_neg,neg_neg,exp_nat_mul,exp_log (sub_pos.mpr b)]

theorem Window.side (h : Window p c) :
    Tendsto (fun n : ℕ => (1-(1-p n)^n)^n) atTop (𝓝 (exp (-exp (-c)))) :=
  poisson_limit h.isolated fun n => pow_nonneg (sub_nonneg.mpr (h.2.1 n)) n

theorem Window.cost (h : Window p c) :
    Tendsto (fun n : ℕ => n*((1-p n)^n * (n*((1-p n)^(n-1)*p n)))) atTop (𝓝 0) := by
  have a := (h.isolated.mul h.isolated).mul
    (h.small.div (tendsto_const_nhds (x:=(1:ℝ)) |>.sub h.small) (by norm_num))
  rw [zero_div,mul_zero] at a
  apply a.congr'
  filter_upwards [h.small.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with n a b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  simp only [Nat.succ_sub_one,pow_succ,Pi.div_apply]
  have e : 1 - p m.succ ≠ 0 := (sub_pos.mpr a).ne'
  field_simp

def noHole (c : ℝ) := exp (-2*exp (-c))

theorem Window.both (h : Window p c) (F : Type) [Field F] [Fintype F] :
    Tendsto (fun n => pr (table (fun _ : Fin n => seed F (h.1 n) (h.2.1 n)) n) cover)
      atTop (𝓝 (noHole c)) := by
  have z : exp (-exp (-c)) * exp (-exp (-c)) = noHole c := by
    rw [← exp_add,noHole];congr 1;ring
  have a := (h.side.mul h.side).sub h.cost
  have b := (h.side.mul h.side).add h.cost
  rw [z,sub_zero] at a
  rw [z,_root_.add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b <;>
    filter_upwards [h.small.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n s <;>
    have e := abs_le.mp (seed_cov F n (h.1 n) (h.2.1 n) s) <;>
    linarith only [e.1,e.2]
