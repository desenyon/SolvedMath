module
public import E.Probe

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F G I : Type} [AddCommGroup G] [Fintype G] [Field F]

theorem product_real_le {f g : I → ℝ} {s : Finset I} (h : ∀ i ∈ s, 0 ≤ f i)
    (d : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have a := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    have b := fun j (hj : j ∈ s) => d j (mem_insert_of_mem hj)
    exact mul_le_mul (d i (mem_insert_self _ _)) (ih a b) (prod_nonneg a)
      ((h i (mem_insert_self _ _)).trans (d i (mem_insert_self _ _)))

theorem exp_close {x : ℝ} (h : x ≤ 1/2) : exp x ≤ 1+x+2*x^2 := by
  have p : 0 < 1-x := by linarith
  apply le_trans (b:=1/(1-x))
  · rw [le_div_iff₀ p]
    calc
      _ ≤ exp x * exp (-x) := mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp (-x)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  rw [div_le_iff₀ p]
  linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

def loss (χ : CharF G) (x : G) : ℝ := 1-(χ x).re

theorem loss_nn (χ : CharF G) (x : G) : 0 ≤ loss χ x :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (χ.norm_apply x))

theorem loss_le (χ : CharF G) (x : G) : loss χ x ≤ 2 := by
  have h := Complex.re_le_norm (-χ x)
  rw [norm_neg,Complex.neg_re,χ.norm_apply] at h
  unfold loss
  linarith

def atten (l e : ℝ) (v : I → G) (s : Finset I) (χ : CharF G) :=
  exp (-(l*(1-e)) * ∑ i ∈ s, loss χ (v i))

def over (e : ℝ) (v : I → G) (s : Finset I) (χ : CharF G) :=
  exp (-(e/4)*e*s.card) * ∏ i ∈ s, (1+2*(e/4)^2 + (e/4)*(χ (v i)).re)

theorem over_exp {e : ℝ} (he : 0 < e) (u : e ≤ 1) (v : I → G) (s : Finset I)
    (χ : CharF G) :
    exp (-(e/4)*e*s.card + e/4*∑ i ∈ s, (χ (v i)).re) ≤ over e v s χ := by
  rw [exp_add,mul_sum,Real.exp_sum,over]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine product_real_le (fun _ _ => (exp_pos _).le) ?_
  intro i _
  have a := loss_nn χ (v i)
  have b := loss_le χ (v i)
  unfold loss at a b
  have t : e/4 * (χ (v i)).re ≤ e/4 := by nlinarith
  refine (exp_close (by linarith : e/4 * (χ (v i)).re ≤ 1/2)).trans ?_
  rw [mul_pow]
  have c : (χ (v i)).re ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (e/4))]

theorem atten_large {e l : ℝ} (he : 0 < e) (u : e ≤ 1) (p : 0 < l)
    (v : I → G) (s : Finset I) (χ : CharF G) :
    atten l e v s χ ≤ exp (-(l*(1-e)^2)*s.card) + over e v s χ := by
  have a := over_exp he u v s χ
  by_cases q : ∑ i ∈ s, (χ (v i)).re ≤ e*s.card
  · apply le_add_of_le_of_nonneg _ ((exp_pos _).le.trans a)
    rw [atten,exp_le_exp]
    simp only [loss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg p.le (sub_nonneg.mpr u))]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  refine le_trans ?_ a
  rw [atten,exp_le_exp]
  apply le_trans (b:=0)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg p.le (by linarith)))
      (sum_nonneg fun _ _ => loss_nn _ _)
  linarith only [mul_le_mul_of_nonneg_left (not_le.mp q).le (show 0 ≤ e/4 by positivity)]

theorem over_sum {e : ℝ} (v : I → G) (s : Finset I) (h : Separate F v s) :
    ∑ χ : CharF G, over e v s χ ≤ size G * exp (-(e^2/8)*s.card) := by
  have a := sep_total v s (1+2*(e/4)^2) (e/4) h
  simp only [sepProbe,AddChar.map_zero_eq_one,Complex.one_re,one_mul] at a
  simp only [over,← mul_sum,a]
  have b : 1+2*(e/4)^2 ≤ exp (2*(e/4)^2) := by linarith [add_one_le_exp (2*(e/4)^2)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (size_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b s.card)
    (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (congrArg exp (by ring))
