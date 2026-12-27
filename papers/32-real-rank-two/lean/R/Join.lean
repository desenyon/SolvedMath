module
public import R.Spill
@[expose] public section
noncomputable section
namespace Plane
open Finset
def pad (A : K) : K := fun u v => if u < 40 ∧ v < 40 then A u v else 0
def res (near : Bool) (e : ℕ) : K := fun u v =>
  if u < 40 ∧ v < 40 then 0 else defect near e u v*wt u*wt v
def diagCost (e : ℕ) : K := fun u v => if u=v then allowance e u else 0

theorem pad_eq {n : ℕ} (hn : 40 ≤ n) (A : K) (x : ℕ → ℝ) :
    qform (range n) (pad A) x = qform (range 40) A x := by
  unfold qform
  rw [←sum_subset (f:=fun i => ∑ j ∈ range n, pad A i j*x i*x j) (range_mono hn)
    (by intro i _ hi; simp [pad,show ¬i < 40 from mt mem_range.mpr hi])]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_subset (f:=fun j => pad A i j*x i*x j) (range_mono hn)
    (by intro j _ hj; simp [pad,show ¬j < 40 from mt mem_range.mpr hj])]
  exact sum_congr rfl fun j hj => by simp [pad,mem_range.mp hi,mem_range.mp hj]

theorem res_le (near : Bool) (e u v : ℕ) : |res near e u v| ≤ spill e u v := by
  unfold res spill
  split
  · simp
  next h =>
    rw [abs_mul,abs_mul,abs_of_pos (wt_pos u),abs_of_pos (wt_pos v),entry]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (defect_bound near e u v h)
      (wt_pos u).le) (wt_pos v).le).trans_eq ?_
    ring

theorem residual_lb (near : Bool) {n e : ℕ} (hn : 40 ≤ n) (he : e ≤ 1) (x : ℕ → ℝ) :
    0 ≤ qform (range n) (diagCost e) x + qform (range n) (res near e) x := by
  have b : (∑ i ∈ range n, ∑ j ∈ range n, spill e i j * (x i ^ 2 + x j ^ 2)) ≤
      2*qform (range n) (diagCost e) x := by
    rw [sum_symm _ _ (spill_sym e),qform]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
    simp only [diagCost,ite_mul,zero_mul,sum_ite_eq,hi,ite_true]
    rw [mul_assoc _ (x i),←sq]
    exact mul_le_mul_of_nonneg_right (spill_sum hn he _) (sq_nonneg _)
  have a : -(∑ i ∈ range n, ∑ j ∈ range n, spill e i j * (x i ^ 2 + x j ^ 2)) ≤
      2*qform (range n) (res near e) x := by
    simp only [qform,mul_sum,←sum_neg_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [←neg_mul]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (res_le near e i j))
      (by positivity)).trans (pair_lb _ _ _)
  linarith

theorem entry_match (near : Bool) (e u v : ℕ) (x : ℕ → ℝ)
    (hx : near = true → e = 0 → x 0 = 0) :
    coeff near e u v * wt u * wt v * x u * x v =
      (pad (core near e) u v + (diagCost e u v + res near e u v))*x u*x v := by
  unfold pad res diagCost
  by_cases h : u < 40 ∧ v < 40
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [core,allowance,h.1,ite_true]
    split
    next a =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at a
      rcases a with ⟨⟨b,c⟩,rfl|rfl⟩ <;> simp [hx b c]
    · ring
  · simp only [h,ite_false,coeff]
    by_cases a : u = v
    · subst v
      simp only [ite_true,allowance,show ¬u<40 by omega,ite_false]
      ring
    · simp only [a,ite_false]
      ring

theorem restricted (near : Bool) {e n : ℕ} (he : e ≤ 1) (hn : 40 ≤ n)
    (y : ℕ → ℝ) (hy : near = true → e = 0 → y 0 = 0) :
    0 ≤ qform (range n) (coeff near e) y := by
  let x := fun i => y i / wt i
  have hx : near = true → e = 0 → x 0 = 0 := fun a b => by simp [x,hy a b]
  have b := add_nonneg (core_pos near he x) (residual_lb near hn he x)
  rw [←pad_eq hn,←qadd,←qadd] at b
  refine b.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [←entry_match near e i j x hx]
  dsimp [x]
  have := wt_pos i
  have := wt_pos j
  field_simp
end Plane
