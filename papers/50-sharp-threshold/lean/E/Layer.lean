module
public import E.Short

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {I G F : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
  [Field F] [Fintype F] {l e : ℝ}

def faded (e x : ℝ) := exp (-(1-e)*x)

theorem faded_le {x : ℝ} (a : e ≤ 1) (b : 0 ≤ x) :
    faded e x ≤ 1 := exp_le_one_iff.mpr
  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr a)) b)

theorem split_exp {x r : ℝ} (h : 0 < e) (u : e ≤ 1) (d : 4 ≤ e*x) (a : r ≤ 1) :
    exp (-x*(1-r)) ≤ (1-faded e x)*r^4 + faded e x := by
  have p : 0 < x := pos_of_mul_pos_right (by linarith : 0 < e*x) h.le
  by_cases q : r ≤ e
  · apply le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr (faded_le u p.le))
      (by positivity))
    rw [faded,exp_le_exp]
    nlinarith
  have z : 0 < r := h.trans (lt_of_not_ge q)
  have b := log_le_sub_one_of_pos (inv_pos.mpr z)
  rw [log_inv] at b
  have m := mul_le_mul_of_nonneg_left b z.le
  rw [mul_sub,mul_inv_cancel₀ z.ne',mul_one] at m
  have y : 4 ≤ r*x := d.trans (mul_le_mul_of_nonneg_right (lt_of_not_ge q).le p.le)
  apply le_trans (b:=r^4)
  · rw [← le_log_iff_exp_le (by positivity),Real.log_pow]
    norm_num
    apply le_of_mul_le_mul_left _ z
    linarith only [m,mul_le_mul_of_nonneg_right y (sub_nonneg.mpr a)]
  linarith only [mul_le_of_le_one_right (show 0 ≤ faded e x from (exp_pos _).le)
    (pow_le_one₀ z.le a (n:=4))]

omit [Nonempty I] in
theorem split_mass (p : Dist I) (v : I → G) (χ : CharF G) {x : ℝ}
    (h : 0 < e) (u : e ≤ 1) (d : 4 ≤ e*x) :
    exp (-x*(1-(mass p v χ).re)) ≤
      (1-faded e x)*(power p v χ)^2 + faded e x := by
  have a := (Complex.re_le_norm _).trans (mass_le p v χ)
  have y := pos_of_mul_pos_right (by linarith : 0 < e*x) h.le
  apply (split_exp h u d a).trans
  gcongr
  · exact sub_nonneg.mpr (faded_le u y.le)
  have w := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (mass p v χ)) 4
  rw [Even.pow_abs (by decide : Even 4)] at w
  exact w.trans_eq (by unfold power;ring)

def decay (l : ℝ) (w : I → ℝ) (v : I → G) (χ : CharF G) :=
  exp (-l * ∑ i, w i * loss χ (v i))

def ratio (e : ℝ) (w : I → ℝ) := (∑ i, w i) - e * size I

omit [Fintype G] in
theorem decay_split (w : I → ℝ) (v : I → G) (χ : CharF G)
    (b : Dist I) (z : ∀ i, ratio e w * b.wt i = w i - e) (l : ℝ) :
    decay l w v χ =
    exp (-(l*e*size I)*(1-(mass (flat I) v χ).re)) *
    exp (-(l*ratio e w)*(1-(mass b v χ).re)) := by
  have a (p : Dist I) : 1-(mass p v χ).re = avg p (fun i => loss χ (v i)) := by
    rw [mass_re]
    simp only [loss,avg_sub,avg_const]
  rw [decay,← exp_add,a,a,flat_sum,neg_mul (l*e*size I),neg_mul (l*ratio e w)]
  congr 1
  rw [mul_assoc (l*e),mul_div_cancel₀ _ (size_pos I).ne',mul_assoc l (ratio _ _),
    avg,mul_sum (a:=ratio e w)]
  simp only [← mul_assoc,z,sub_mul,sum_sub_distrib,← mul_sum]
  ring

omit [Nonempty I] in
theorem decay_atten (w : I → ℝ) (v : I → G) (χ : CharF G) (b : Dist I)
    (z : ∀ i, ratio e w * b.wt i = w i - e) (r : ∀ i, 1 ≤ w i) (u : e ≤ 1)
    (p : 0 < l) (s : Finset I) :
    exp (-(l*ratio e w)*(1-(mass b v χ).re)) ≤ atten l e v s χ := by
  have a : 1-(mass b v χ).re = avg b (fun i => loss χ (v i)) := by
    rw [mass_re]
    simp only [loss,avg_sub,avg_const]
  rw [atten,exp_le_exp,a,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc,mul_assoc,avg]
  apply mul_le_mul_of_nonneg_left _ p.le
  rw [mul_sum,mul_sum (a:=ratio e w)]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => mul_nonneg (sub_nonneg.mpr u) (loss_nn χ (v i)))).trans
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,z]
  exact mul_le_mul_of_nonneg_right (by linarith [r i]) (loss_nn _ _)

structure Layer (e l : ℝ) (w : I → ℝ) (b : Dist I) (f u : ℝ) : Prop where
  ep : 0 < e
  eu : e ≤ 1/2
  lp : 0 < l
  lb : ∀ i, 1 ≤ w i
  matchWt : ∀ i, ratio e w * b.wt i = w i - e
  thick : 4 ≤ e*(l*e*size I)
  rest : 4 ≤ e*(l*ratio e w)
  first : f = faded e (l*e*size I)
  last : f * faded e (l*ratio e w) ≤ u

variable {w : I → ℝ} {b : Dist I} {f u : ℝ}

omit [Nonempty I] in
theorem Layer.pos (h : Layer e l w b f u) : 0 ≤ f := h.first.symm ▸ (exp_pos _).le

theorem Layer.cap (h : Layer e l w b f u) : f ≤ 1 := by
  rw [h.first]
  exact faded_le (by linarith [h.eu]) (mul_nonneg (mul_nonneg h.lp.le h.ep.le) (size_pos I).le)

omit [Nonempty I] in
theorem Layer.nonneg (h : Layer e l w b f u) : 0 ≤ u :=
  (mul_nonneg h.pos (exp_pos _).le).trans h.last

theorem Layer.split (h : Layer e l w b f u) (v : I → G) (s : Finset I) (χ : CharF G) :
    decay l w v χ ≤ (1-f) * mainTerm l e v s χ + f * power b v χ + u := by
  have t := decay_atten w v χ b h.matchWt h.lb (by linarith [h.eu]) h.lp s
  have a := split_mass (flat I) v χ h.ep (by linarith [h.eu]) h.thick
  rw [← h.first] at a
  have d := split_mass b v χ h.ep (by linarith [h.eu]) h.rest
  rw [decay_split w v χ b h.matchWt]
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_
  rw [add_mul,add_assoc,mainTerm,← mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left t
    (mul_nonneg (sub_nonneg.mpr h.cap) (sq_nonneg _)))
  apply (mul_le_mul_of_nonneg_left d h.pos).trans
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ h.pos) h.last
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (exp_pos _).le))
  exact pow_le_of_le_one (power_nn _ _ _) (power_le _ _ _) (by decide)
