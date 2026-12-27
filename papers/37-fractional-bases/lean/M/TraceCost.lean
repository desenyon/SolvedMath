module
public import M.Functions

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Finset

def frac (x t : ℝ) := 1 - 1/(1+t*x)
def qcost (x : ℝ) := ∫ t in (0:ℝ)..1, frac x t

variable {x y t : ℝ}

theorem frac_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    frac y t ≤ frac x t + t/(1+t*x)^2 * (y-x) := by
  have he : frac x t + t/(1+t*x)^2 * (y-x) - frac y t =
      (t*(y-x))^2 / ((1+t*x)^2*(1+t*y)) := by
    unfold frac
    field_simp; ring
  rw [←sub_nonneg,he]; positivity

theorem frac_int (hx : 0 ≤ x) : IntervalIntegrable (frac x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 1+t*x ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.1 hx)).ne'
  unfold frac
  exact continuousOn_const.sub (continuousOn_const.div (by fun_prop) hn)

theorem cost_eq (hx : 0 ≤ x) : x*qcost x = cost x := by
  let F := fun t => t*x - log (1+t*x)
  have h : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt F (x * frac x t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.1 hx)
    have hd := (hasDerivAt_id' t).mul_const x
    convert hd.sub ((hd.const_add 1).log hp.ne') using 1
    unfold frac; ring
  rw [qcost,←intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h ((frac_int hx).const_mul x)]
  simp [F,cost]

variable {D K : Type} [Fintype D] [Fintype K] {l p : D → ℝ}

theorem qcost_bound (hx : 0 ≤ x) (hl : ∀ d, 0 ≤ l d) (hp : ∀ d, 0 ≤ p d)
    (hs : ∑ d, p d = 1) (ha : ∑ d, p d * l d = x) :
    ∑ d, p d * qcost (l d) ≤ qcost x := by
  have hi (d : D) : IntervalIntegrable (fun t => p d * frac (l d) t) volume 0 1 :=
    (frac_int (hl d)).const_mul _
  have hj : IntervalIntegrable (fun t => ∑ d, p d * frac (l d) t) volume 0 1 := by
    have hsum := IntervalIntegrable.sum univ (fun d _ => hi d)
    convert hsum using 1
    funext t; rw [Finset.sum_apply]
  unfold qcost
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun d _ => hi d)]
  apply intervalIntegral.integral_mono_on zero_le_one hj (frac_int hx)
  intro t ht
  apply le_trans (sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left
    (frac_bound hx (hl d) ht.1) (hp d)))
  simp only [mul_add,mul_left_comm (p _) (t/(1+t*x)^2),sum_add_distrib,
    mul_sub,sum_sub_distrib,←mul_sum,←sum_mul,hs,ha]
  ring_nf
  exact le_rfl

theorem trace_cost {x : K → ℝ} (hx : ∀ i, 0 < x i) (hl : ∀ d, 0 ≤ l d)
    (P : K → D → ℝ) (hp : ∀ i d, 0 ≤ P i d) (hs : ∀ i, ∑ d, P i d = 1)
    (ha : ∀ i, ∑ d, P i d * l d = x i) (hc : ∀ d, ∑ i, weight (x i)*P i d = l d) :
    ∑ d, cost (l d) ≤ ∑ i, (1-tilt (x i))*cost (x i) := by
  calc
    _ = ∑ d, ∑ i, weight (x i) * (P i d * qcost (l d)) := by
      apply sum_congr rfl
      intro d _
      simp only [←mul_assoc,←sum_mul,hc,cost_eq (hl d)]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [←mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (qcost_bound (hx i).le hl (hp i) (hs i) (ha i))
        (weight_pos (hx i)).le)
      rw [weight,mul_comm (x i),mul_assoc,cost_eq (hx i).le]

end Modulus
