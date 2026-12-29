module
public import P.Induction

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data

variable {x y t a b r v R : ℝ}

theorem split_cost (hx : 1000 ≤ x) (ht : x ≤ t) (hy : 0 ≤ y)
    (far : 1/2 ≤ y → x/2 ≤ a) (hv : t*v = a) (hr : (1-v)^2 ≤ r)
    (hb : 0 ≤ b) (hu : b+10*y ≤ a) (rr : (1-y)^4 ≤ R) :
    exp (-a) ≤ (1-1/x^2)*(R*exp (-((1-1/x)*b))) + 1/x^2*r + exp (1/x-t) := by
  have p : 0 < x := by linarith
  have q : 1/x ≤ 1/10 := by rw [div_le_iff₀ p];linarith
  have g : 1/x^2 ≤ 1/x := by gcongr;nlinarith
  have k : 0 ≤ 1-1/x^2 := by linarith
  by_cases h : 1/2 ≤ y
  · rw [add_assoc]
    have rp := (show 0 ≤ (1-y)^4 by positivity).trans rr
    exact le_add_of_nonneg_of_le (by positivity) (fallback hx ht (far h) hv hr)
  have j : 0 ≤ b+10*y := by positivity
  have w : 0 ≤ a := j.trans hu
  have f : 0 ≤ a-(1-1/x)*(b+10*y)-1/x^2*a := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-1/x by linarith),
      mul_le_mul_of_nonneg_right g w]
  have c := extraction (j:=0) (y:=0) (e:=1/x) hx ht le_rfl (by simpa using w)
    hv hr j hu (fun _ => by simpa using f)
  have z := c.resolve_right (fun e => by linarith [e.1])
  rw [pow_zero,one_mul] at z
  have m := logarithmic (j:=4) (b:=(1-1/x)*10*y) hy (by linarith) (by
    push_cast
    have d : 4 ≤ (1-1/x)*10*(1-y) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right d hy])
  apply z.trans
  apply add_le_add_left
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ k
  rw [show -((1-1/x)*(b+10*y)) = -((1-1/x)*10*y) + -((1-1/x)*b) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (m.trans rr) (exp_pos _).le
