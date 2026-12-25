import Many.Schedule
import Many.Stirling

/-! Elementary summation of the cost of the color exposures. -/
noncomputable section
namespace Many
open Real Finset
open scoped Nat

lemma nextlog {x : ℝ} (p : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ x*(log (x+1) - log x) ≤ 1 := by
  have q : 0 < x+1 := by positivity
  have a := log_le_sub_one_of_pos (div_pos p q)
  have b := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div p.ne' q.ne'] at a
  rw [log_div q.ne' p.ne',add_div,div_self p.ne'] at b
  constructor
  · have m : 1/(x+1) + x/(x+1) = 1 := by rw [← add_div,add_comm,div_self q.ne']
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ p).mp (by linarith)

lemma sums {q : ℕ} (h : 1 ≤ q) :
    (∑ j ∈ range q, 1/((j:ℝ)+1)) ≤ L q ∧
    q*log (q:ℝ) - q ≤ log (q !:ℝ) ∧ log (q !:ℝ) ≤ q*log (q:ℝ) - q + L q := by
  induction q, h using Nat.le_induction with
  | base => norm_num [L]
  | succ q h ih =>
    have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from h)
    obtain ⟨a,b⟩ := nextlog p
    have t := (div_le_iff₀ (by positivity : 0 < (q:ℝ)+1)).mp a
    unfold L at *
    rw [sum_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) (by positivity)]
    exact ⟨by linarith,by linarith,by linarith⟩

lemma sumlog (q : ℕ) : (∑ j ∈ range q, log ((j:ℝ)+1)) = log (q !:ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) (by positivity),add_comm]

def C₀ (k : ℕ) := 3+3*log ((k:ℝ)^2+1)
lemma Cpos (k : ℕ) : 0 ≤ C₀ k := by
  have z := log_nonneg (by simp : (1:ℝ) ≤ (k:ℝ)^2+1)
  unfold C₀;positivity

lemma base_le {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) {r : ℝ} (hr : 0 < r) (h : r ≤ q) :
    base k r ≤ (k:ℝ)/2 * (2*log k - 1) - log (k !:ℝ) + k/2 * log r +
      C₀ k * L q * (1/r) := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pp : 0 < (k:ℝ) := by linarith
  have qp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have p : 0 < scale k r := by unfold scale;positivity
  have t : scale k r+1 ≤ ((k:ℝ)^2+1)*q := by
    unfold scale
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]
  have d := log_le_log (by positivity) t
  rw [log_mul (by positivity) (by linarith)] at d
  have f : 3 + 3*log (scale k r+1) ≤ C₀ k * L q := by
    unfold C₀ L
    have j := log_nonneg (by simp : (1:ℝ) ≤ (k:ℝ)^2+1)
    linarith [mul_nonneg j (log_nonneg qp)]
  have z := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right f p.le)
    (by positivity : (0:ℝ) ≤ k/2)
  have m : (k:ℝ)/2 * (C₀ k * L q / scale k r) ≤ C₀ k * L q * (1/r) := by
    have n := mul_nonneg (Cpos k) (show 0 ≤ L q by linarith [Lge hq])
    unfold scale
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right kp n]
  have l : log (scale k r) = 2*log k + log r := by
    rw [scale,log_mul (by positivity) hr.ne',log_pow];norm_num
  rw [base,l]
  linarith only [z.trans m]

lemma base_total {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ∑ j ∈ range q, base k ((j:ℝ)+1) ≤ log (Cube.center q k) +
      (C₀ k + k/2) * L q ^2 := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have a := sum_le_sum (s:=range q) (fun j hj => base_le hk hq (r:=(j:ℝ)+1)
    (by positivity) (by exact_mod_cast (show j+1 ≤ q from mem_range.mp hj)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    ← mul_sum,sumlog] at a
  have b := mul_le_mul_of_nonneg_left (sums hq).1
    (mul_nonneg (Cpos k) (show 0 ≤ L q by linarith [Lge hq]))
  have c := mul_le_mul_of_nonneg_left (sums hq).2.2 (by positivity : (0:ℝ) ≤ k/2)
  have l := (sums (Nat.mul_pos hk hq)).2.1
  rw [Nat.cast_mul,log_mul kp.ne' qp.ne'] at l
  have u := mul_le_mul_of_nonneg_left (show L q ≤ L q^2 by nlinarith [Lge hq]) kp.le
  rw [Cube.center,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_sqrt qp.le,Nat.cast_mul]
  linarith only [a,b,c,l,u]

def extra (k : ℕ) := exp 1*exp 2 + (tailCost k + R k ^2) * (exp 1)^2

lemma loss {q : ℕ} (hq : 1 ≤ q) (h : tilt q * L q ≤ 1) (k : ℕ) :
    (q:ℝ)*err k (w q) ≤ √(q:ℝ) + extra k * L q ^2 := by
  have p : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have sqr := sq_sqrt p.le
  have rp : 0 < √(q:ℝ) := by positivity
  have pos : 0 ≤ tilt q * L q :=
    mul_nonneg (by unfold tilt;positivity) (by linarith [Lge hq])
  have z := mul_le_mul_of_nonneg_right (add_one_le_exp (-(tilt q * L q)))
    (exp_pos (tilt q * L q)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at z
  have u : exp (tilt q*L q) ≤ 1 + exp 1 * (tilt q*L q) := by
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) pos]
  have a : (q:ℝ)*w q ≤ √(q:ℝ) + exp 1*exp 2 * L q := by
    unfold w
    rw [← mul_div_assoc,div_le_iff₀ rp]
    have l : √(q:ℝ)*exp (exp 2 / √(q:ℝ)*L q) ≤ √(q:ℝ) + exp 1*exp 2*L q := by
      have b := mul_le_mul_of_nonneg_left u rp.le
      unfold tilt at b
      refine b.trans_eq ?_
      field_simp
    unfold tilt
    nlinarith only [mul_le_mul_of_nonneg_left l rp.le,
      congrArg (fun t : ℝ => t * exp (exp 2 / √(q:ℝ)*L q)) sqr]
  have b : (q:ℝ)*w q ^2 ≤ (exp 1)^2 := by
    rw [w,div_pow,sqr,mul_div_cancel₀ _ p.ne']
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr h) 2
  have t : 0 ≤ tailCost k + R k ^2 := by unfold tailCost;positivity
  have s : L q ≤ L q^2 := by nlinarith [Lge hq]
  have m := mul_le_mul_of_nonneg_left b t
  have v := mul_le_mul_of_nonneg_left s (show 0 ≤ exp 1*exp 2 by positivity)
  have y := mul_le_mul_of_nonneg_left ((Lge hq).trans s)
    (mul_nonneg t (sq_nonneg (exp 1)))
  unfold err extra
  linarith only [a,m,v,y]

def constant (k : ℕ) := C₀ k + k/2 + extra k

theorem upper (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] {k : ℕ}
    (hk : 1 ≤ k) (h : tilt (Fintype.card C) * L (Fintype.card C) ≤ 1)
    (s : Schedule k (Fintype.card C) (w (Fintype.card C)) (bias (Fintype.card C))) :
    let q := Fintype.card C
    log (Palette.B C k) ≤ log (Cube.center q k) + √(q:ℝ) + constant k * L q ^ 2 := by
  dsimp only
  refine (growth C hk s).trans ?_
  rw [priceSum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold constant
  linarith only [base_total hk (show 1 ≤ Fintype.card C from Fintype.card_pos),
    loss (show 1 ≤ Fintype.card C from Fintype.card_pos) h k]
end Many
