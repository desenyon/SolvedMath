module
public import L.Level
@[expose] public section
noncomputable section
namespace Lag
open Real MeasureTheory

def layer (i b j : ℕ) (x : ℝ) :=
  if i = 0 then slice b j x 0
  else i * ∫ s in (0:ℝ)..edge x, s^(i-1) * slice b j x s

theorem slice_fix (b j : ℕ) (x : ℝ) : Continuous (slice b j x) :=
  (slice_ct b j).comp (f:=fun y : ℝ => (x,y)) ((continuous_const (y:=x)).prodMk continuous_id')

theorem layer_step (i b j : ℕ) (x : ℝ) :
    layer (i+1) b j x = (2*(i+1:ℝ)/(b+1)) * layer i (b+1) (j+1) x := by
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=0) (b:=edge x) (u:=fun s => s^i) (u':=fun s => (i:ℝ)*s^(i-1))
    (v:=slice (b+1) (j+1) x) (v':=fun s => -((b:ℝ)+1)/2 * slice b j x s)
    (fun s _ => by simpa using! (hasDerivAt_id' s).pow i)
    (fun s _ => slice_deriv b j x s) ((by fun_prop : Continuous (fun s : ℝ => (i:ℝ)*s^(i-1))).intervalIntegrable _ _)
    ((continuous_const.mul (slice_fix b j x)).intervalIntegrable _ _)
  have h₁ (s : ℝ) : s ^ i * (-((b:ℝ)+1)/2 * slice b j x s) =
      -((b:ℝ)+1)/2 * (s^i * slice b j x s) := by ring
  simp only [slice_edge,mul_zero,h₁,mul_assoc (↑i : ℝ),intervalIntegral.integral_const_mul] at he
  have hb : 0 < (b:ℝ)+1 := by positivity
  rw [layer,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    layer,div_mul_eq_mul_div,eq_div_iff hb.ne']
  split
  next hi =>
    subst i
    simp only [Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul] at he ⊢
    linarith
  next hi =>
    rw [zero_pow hi,zero_mul] at he
    linear_combination -2*((i:ℝ)+1) * he

theorem layer_formula (i b j : ℕ) (x : ℝ) :
    layer i b j x = (2^i * fac b * fac i / fac (b+i)) * slice (b+i) (j+i) x 0 := by
  induction i generalizing b j with
  | zero => simp [layer,div_self (fp _).ne']
  | succ i ih =>
    rw [layer_step,ih,show b+1+i=b+(i+1) by omega,show j+1+i=j+(i+1) by omega,
      fac_succ b,fac_succ i,pow_succ]
    have hb := fp b
    have hi := fp i
    have hf := fp (b+(i+1))
    have hp : 0 < (b:ℝ)+1 := by positivity
    field_simp
end Lag
