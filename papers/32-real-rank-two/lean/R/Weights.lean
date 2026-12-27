module
public import R.Sound
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Plane
open Finset
def fac (n : ℕ) : ℝ := n.factorial
def wt (u : ℕ) : ℝ := (w 0:ℝ)/(2^u*fac u)

theorem fp (i : ℕ) : 0 < fac i := by unfold fac; positivity

theorem fac_succ (i : ℕ) : fac (i+1) = (i+1:ℝ)*fac i := by
  simp [fac,Nat.factorial_succ]

@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]

theorem w0 : 0 < (w 0 : ℝ) := by
  exact_mod_cast (by decide +kernel : 0 < w 0)

theorem wt_pos (i : ℕ) : 0 < wt i := by
  have := w0
  have := fp i
  unfold wt
  positivity

theorem wt_succ (i : ℕ) : 2*(i+1:ℝ)*wt (i+1) = wt i := by
  rw [wt,wt,fac_succ,pow_succ]
  have := fp i
  field_simp

@[simp] theorem wt_zero : wt 0 = (w 0 : ℝ) := by simp [wt]

theorem wt_eq {i : ℕ} (hi : i < 40) : wt i = w i := by
  rw [wt,div_eq_iff (by have := fp i; positivity),fac]
  suffices w 0 = w i * ((2:ℤ)^i*i.factorial) by exact_mod_cast this
  simp only [w,sf_eq,Nat.sub_zero,Nat.factorial_zero,Nat.div_one]
  norm_cast
  rw [mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel (by omega),
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega : i ≤ 39))]

def entry (r v : ℕ) := fac (r+v)*wt v
def maxRow (r : ℕ) := 2^(r+1)*fac r*(w 0:ℝ)

theorem entry_zero (v : ℕ) : entry 0 (v+1) = entry 0 v / 2 := by
  simp only [entry,zero_add,fac_succ]
  rw [←wt_succ v]
  ring

theorem entry_step (r v : ℕ) :
    entry (r+1) (v+1) = (r+1:ℝ)*entry r (v+1) + entry (r+1) v / 2 := by
  unfold entry
  rw [show r+1+(v+1)=(r+1+v)+1 by omega,show r+(v+1)=r+1+v by omega,
    fac_succ,←wt_succ v]
  push_cast
  ring

theorem sum_div (s : Finset ℕ) (x : ℕ → ℝ) : (∑ i ∈ s, x i)/2 = ∑ i ∈ s, x i/2 := by
  simp only [div_eq_mul_inv,sum_mul]

theorem row_sum (r n : ℕ) :
    ∑ v ∈ range n, entry r v ≤ maxRow r := by
  induction n generalizing r with
  | zero =>
    rw [range_zero,sum_empty]
    have := fp r
    have := w0
    unfold maxRow
    positivity
  | succ n ih =>
    induction r with
    | zero =>
      rw [sum_range_succ']
      simp only [entry_zero,←sum_div]
      have e : maxRow 0 = 2*entry 0 0 := by simp [maxRow,entry]
      linarith [ih 0]
    | succ r hr =>
      rw [sum_range_succ'] at hr ⊢
      simp only [entry_step,sum_add_distrib,←mul_sum,←sum_div]
      have e : maxRow (r+1) = 2*(r+1:ℝ)*maxRow r := by
        unfold maxRow
        rw [fac_succ,pow_succ]
        ring
      have b : entry (r+1) 0 = (r+1:ℝ)*entry r 0 := by simp [entry,fac_succ,mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (r+1:ℝ) by positivity),ih (r+1),e,b]
def factor (u e : ℕ) : ℝ := 2^(2*u+e+1)*fac u*fac (u+e)

theorem factor_le (u e : ℕ) (hu : 40 ≤ u) (he : e ≤ 1) :
    10 * factor u e ≤ 3 * fac (2*u+e+1) := by
  induction u,hu using Nat.le_induction with
  | base =>
    interval_cases e <;> unfold factor fac <;> norm_cast
  | succ u _ ih =>
    have t : factor (u+1) e = 4*(u+1:ℝ)*(u+e+1:ℝ)*factor u e := by
      unfold factor
      rw [show 2*(u+1)+e+1=2*u+e+1+2 by omega,pow_add,show u+1+e=u+e+1 by omega,
        fac_succ u,fac_succ (u+e)]
      push_cast
      ring
    rw [t,show 2*(u+1)+e+1=2*u+e+1+1+1 by omega,fac_succ,fac_succ (2*u+e+1)]
    push_cast
    have b : 4*(u+1:ℝ)*(u+e+1:ℝ) ≤ (2*u+e+1+1+1:ℝ)*(2*u+e+1+1:ℝ) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) e]
    linarith only [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 4*(u+1:ℝ)*(u+e+1:ℝ)),
      mul_le_mul_of_nonneg_right b (fp (2*u+e+1)).le]

theorem tail_cost (u e : ℕ) (hu : 40 ≤ u) (he : e ≤ 1) :
    2 * maxRow (u+e) ≤ sharp * fac (2*u+e+1) * wt u := by
  have f : maxRow (u+e) = factor u e * wt u := by
    unfold maxRow factor wt
    rw [show 2*u+e+1=u+(u+e+1) by omega,pow_add _ u (u+e+1)]
    have := fp u
    field_simp
  rw [f,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (wt_pos u).le
  linarith only [factor_le u e hu he,
    mul_le_mul_of_nonneg_right sharp_lo (fp (2*u+e+1)).le]
end Plane
