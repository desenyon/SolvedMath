module
public import M.Entropy
public import M.Sums
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
noncomputable section
namespace Spectral
open Real Finset
set_option maxHeartbeats 1800000
variable {I : Type*} [Fintype I] {a : I → ℝ}

def binaryRow (a : I → ℝ) : Prop := ∀ i, a i = 0 ∨ a i = 1/2
def ent (a : I → ℝ) := ∑ i, (1-a i)*log (1-a i)
def factor (a : I → ℝ) := ∏ i, (1-a i)^(1-a i)

theorem Simplex.large (d : Simplex a) (i : I) (hi : 1/2 < a i) : 0 < ∑ j, W (a j) := by
  classical
  have ht : ∑ j ∈ univ.erase i, a j = 1-a i := by rw [sum_erase_eq_sub (mem_univ i),d.total]
  have tr (j : I) (hj : j ∈ univ.erase i) : a j ≤ 1-a i := (atom d.pos hj).trans_eq ht
  have bound (s : ℝ) (hs : ∀ j ∈ univ.erase i, s*a j ≤ W (a j)) :
      s*(1-a i)+W (a i) ≤ ∑ j, W (a j) := by
    have h := sum_le_sum hs
    rw [← mul_sum,ht,sum_erase_eq_sub (mem_univ i)] at h
    linarith only [h]
  rcases le_total (a i) (7/10) with h|h
  · have p := bound (W (1-a i)/(1-a i))
      (fun j hj => w_ratio (d.pos j) (tr j hj) (by linarith) (by linarith))
    rw [div_mul_cancel₀ _ (by linarith)] at p
    linarith only [p,binary hi (by linarith : a i < 1)]
  · have p := bound (9/1000) (fun j hj => (mul_le_mul_of_nonneg_right small_data.1
      (d.pos j)).trans (w_small (d.pos j) (by linarith [tr j hj])))
    linarith only [p,w_large h (d.le i)]

theorem Simplex.sumW (d : Simplex a) :
    0 ≤ ∑ j, W (a j) ∧ ((∑ j, W (a j)) = 0 ↔ binaryRow a) := by
  have b0 (b : binaryRow a) : ∑ j, W (a j) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rcases b j with h|h
    · rw [h,W_zero]
    · rw [h,W_half]
  by_cases h : ∀ i, a i ≤ 1/2
  · have he (j : I) (_ : j ∈ univ) := w_nonneg (d.pos j) (h j)
    refine ⟨sum_nonneg he,fun e i => ?_,b0⟩
    have p := (sum_eq_zero_iff_of_nonneg he).mp e i (mem_univ i)
    rcases (d.pos i).eq_or_lt with t|t
    · exact .inl t.symm
    rcases (h i).eq_or_lt with u|u
    · exact .inr u
    exact ((w_positive t u).ne' p).elim
  push Not at h
  obtain ⟨i,hi⟩ := h
  have u := d.large i hi
  exact ⟨u.le,fun e => (u.ne' e).elim,b0⟩

theorem Simplex.W_id (d : Simplex a) :
    ∑ i, W (a i) = ent a+1/2+log 2-h (t2 a) (t3 a) := by
  unfold W
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,d.total]
  unfold ent h t2 t3 c
  ring

theorem Simplex.exp_ent (d : Simplex a) : exp (ent a) = factor a := by
  rw [ent,exp_sum,factor]
  refine prod_congr rfl fun i _ => ?_
  rcases (sub_nonneg.mpr (d.le i)).eq_or_lt with e|e
  · rw [← e];simp
  rw [rpow_def_of_pos e,mul_comm]

theorem Simplex.factor_eq (d : Simplex a) :
    exp (log 2+2*ent a) = 2*factor a^2 := by
  rw [exp_add,exp_log (by norm_num),two_mul (ent a),exp_add,d.exp_ent,sq]

theorem Simplex.factor_bound (d : Simplex a) :
    h (t2 a) (t3 a) ≤ 2*factor a^2 ∧
    (h (t2 a) (t3 a) = 2*factor a^2 ↔ binaryRow a) := by
  have p := d.hpos
  have u := log_le_sub_one_of_pos (show 0 < 2*h (t2 a) (t3 a) by positivity)
  rw [log_mul (by norm_num) p.ne'] at u
  have l : log (h (t2 a) (t3 a))+2*(∑ i, W (a i)) ≤ log 2+2*ent a := by
    linarith only [d.W_id,u]
  rw [← d.factor_eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [exp_log p] using exp_le_exp.mpr
      (show log (h (t2 a) (t3 a)) ≤ log 2+2*ent a by linarith only [l,d.sumW.1])
  · intro e
    have g := congrArg log e
    rw [log_exp] at g
    exact d.sumW.2.mp (by linarith only [g,l,d.sumW.1])
  · intro b
    have sq : t2 a = 1/2 := by
      unfold t2
      rw [show (1:ℝ)/2=1/2*∑ i, a i by rw [d.total,mul_one],mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases b i with g|g <;> rw [g] <;> norm_num
    have cu : t3 a = 1/4 := by
      unfold t3
      rw [show (1:ℝ)/4=1/4*∑ i, a i by rw [d.total,mul_one],mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases b i with g|g <;> rw [g] <;> norm_num
    have hh : h (t2 a) (t3 a) = 1/2 := by rw [sq,cu];norm_num [h,c]
    rw [hh,show log 2+2*ent a = -log 2 by linarith only [d.W_id,d.sumW.2.mpr b,hh],
      exp_neg,exp_log (by norm_num),one_div]
end Spectral
