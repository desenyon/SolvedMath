module
public import S.Arc
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace Four
open Real MeasureTheory Finset
open scoped ComplexConjugate

theorem ave_swap (f : ℝ → ℝ → ℂ) (h : Continuous (Function.uncurry f)) :
    ave (fun x => ave (f x)) = ave (fun y => ave fun x => f x y) := by
  let m := volume.restrict (Set.Ioc (0:ℝ) (2*π))
  have hi : Integrable (Function.uncurry f) (m.prod m) := by
    unfold m
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [ave,intervalIntegral.integral_div]
  simp only [
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)]
  rw [integral_integral_swap hi]

def diagonal (k : ℕ) (a b c d : ℂ) :=
  ave fun x => ((a+b*ang x)*(d+c*conj (ang x)))^k

theorem diagonal_sum (k : ℕ) (a b c d : ℂ) :
    diagonal k a b c d = ∑ i ∈ range (k+1),
      (b^i * a^(k-i) * k.choose i) * (c^i * d^(k-i) * k.choose i) := by
  let s := range (k+1)
  let g := fun (a b : ℂ) (i : ℕ) => b^i * a^(k-i) * k.choose i
  have he (a b z : ℂ) :
      (a+b*z)^k = ∑ i ∈ s, g a b i * z^i := by
    rw [add_comm,add_pow]
    exact sum_congr rfl fun i _ => by unfold g;ring
  let u := fun i j x => (g a b i * g d c j) * (ang x^i * conj (ang x)^j)
  have hu (i j) : Continuous (u i j) := by unfold u;fun_prop
  have e (x : ℝ) : ((a+b*ang x)*(d+c*conj (ang x)))^k =
      ∑ i ∈ s, ∑ j ∈ s, u i j x := by
    rw [mul_pow,he,he,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold u;ring
  unfold diagonal
  simp_rw [e]
  rw [ave_sum s (fun i x => ∑ j ∈ s, u i j x)
      (fun i _ => continuous_finsetSum s fun j _ => hu i j)]
  refine sum_congr rfl fun i hi => ?_
  rw [ave_sum s (u i) (fun j _ => hu i j)]
  simp only [u,ave_mul,ave_orth,mul_ite,mul_one,mul_zero,sum_ite_eq,s,hi,ite_true,g]

theorem diagonal_scale (k : ℕ) (a b c d L R : ℂ) :
    diagonal k (a*L) (b*R) (c*L) (d*R) = diagonal k a b c d * (L*R)^k := by
  rw [diagonal_sum,diagonal_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [show (L*R)^k = (L*R)^i*(L*R)^(k-i) by
    rw [←pow_add,Nat.add_sub_of_le (mem_range.mp hi |> Nat.le_of_lt_succ)]]
  simp only [mul_pow]
  ring

def compVal (a b c d p q r s : ℂ) (y x : ℝ) : ℂ :=
  ((a*p+b*ang y*r + (a*q+b*ang y*s)*ang x) *
   (c*q+d*ang y*s + (c*p+d*ang y*r)*conj (ang x)))*conj (ang y)

theorem composition (k : ℕ) (a b c d p q r s : ℂ) :
    diagonal k a b c d * diagonal k p q r s =
      ave fun y => ave fun x => compVal a b c d p q r s y x ^ k := by
  rw [ave_swap (fun y x => compVal a b c d p q r s y x ^ k)
    (by unfold Function.uncurry compVal; fun_prop)]
  unfold diagonal
  rw [←ave_mul]
  congr 1
  funext x
  have hx : s+r*conj (ang x) = (r+s*ang x)*conj (ang x) := by
    rw [add_mul,mul_assoc s,ang_mul];ring
  rw [hx,←mul_assoc,mul_pow,←mul_assoc]
  change diagonal k a b c d * _ * _ = _
  rw [←diagonal_scale]
  unfold diagonal
  rw [show ∀ (f : ℝ → ℂ) (v : ℂ), ave f * v = ave fun u => f u * v from fun f v => by
    simp only [ave,intervalIntegral.integral_mul_const];ring]
  congr 1
  funext y
  rw [←mul_pow]
  congr 1
  unfold compVal
  rw [ang_conj,ang_conj]
  field_simp [ang_ne]
  ring
end Four
