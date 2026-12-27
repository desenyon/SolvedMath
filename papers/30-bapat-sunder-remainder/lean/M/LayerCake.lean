module
public import M.Sort
public import M.Witness

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Real
variable {n : ℕ} {B : Type} [Fintype B] [Nonempty B]

def base (V : Fin n → B → ℂ) := fac n * (gram V).permanent.re

omit [Nonempty B] in
theorem base_nn (V : Fin n → B → ℂ) : 0 ≤ base V :=
  mul_nonneg (fac_nn _) (gram_real V).2

theorem first_norm (V : Fin n → B → ℂ) (f : Fin n → ℝ) (k : ℕ) :
    size (mark V (ind (first f k))) ≤ √(base V) * √k := by
  apply square_root_le (by positivity)
  rw [mark_gram,Fintype.card_fin,mul_pow,sq_sqrt (base_nn _),sq_sqrt (by positivity)]
  unfold base
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (fac_nn _)
  rw [mul_comm]
  exact (ind_bound V _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (first_le f k)) (gram_real _).2)

theorem layer_sum (V : Fin n → B → ℂ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    size (mark V (fun i => (f i:ℂ))) ≤ √(base V) * ∑ j ∈ range n, sorted f j * gap j := by
  rw [split_mark,←gap_telescope _ _ (sorted_last f),mul_sum]
  refine (size_sum _ _).trans (sum_le_sum fun j hj => ?_)
  have a := increase hf j (mem_range.mp hj)
  rw [size_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (first_norm V f (j+1)) a

theorem layer_sq (hn : 1 ≤ n) (V : Fin n → B → ℂ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    size (mark V (fun i => (f i:ℂ)))^2 ≤ base V * ((∑ i, f i^2) * limitD n) := by
  refine (pow_le_pow_left₀ (size_nn _) (layer_sum V f hf) 2).trans ?_
  rw [mul_pow,sq_sqrt (base_nn V)]
  refine mul_le_mul_of_nonneg_left ?_ (base_nn V)
  refine (sum_mul_sq_le_sq_mul_sq (range n) (sorted f) gap).trans ?_
  rw [sorted_sq]
  exact mul_le_mul_of_nonneg_left (gap_sum hn) (sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype B] [Nonempty B] in
theorem mark_sub (V : Fin n → B → ℂ) (t u : Fin n → ℂ) :
    mark V (t-u) = mark V t - mark V u := by
  funext p
  simp only [mark,flag,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem real_mark (hn : 1 ≤ n) (V : Fin n → B → ℂ) (f : Fin n → ℝ) :
    size (mark V (fun i => (f i:ℂ)))^2 ≤
      2 * base V * ((∑ i, f i^2) * limitD n) := by
  let u := fun i => max (f i) 0
  let v := fun i => max (-f i) 0
  have e : (fun i => (f i:ℂ)) = (fun i => (u i:ℂ)) - (fun i => (v i:ℂ)) := by
    funext i
    rw [Pi.sub_apply,←Complex.ofReal_sub]
    congr 1
    simp only [u,v,_root_.max_def]
    split_ifs <;> linarith
  have sq : ∑ i, f i^2 = (∑ i, u i^2) + ∑ i, v i^2 := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [u,v,_root_.max_def]
    split_ifs <;> first | ring1 | nlinarith
  rw [e,mark_sub,sq]
  have a := layer_sq hn V u (fun i => le_max_right _ _)
  have b := layer_sq hn V v (fun i => le_max_right _ _)
  apply (pow_le_pow_left₀ (size_nn _) (size_sub _ _) 2).trans
  linarith only [a,b,sq_nonneg (size (mark V (fun i => (u i:ℂ))) -
    size (mark V (fun i => (v i:ℂ))))]

theorem real_quad (hn : 1 ≤ n) (V : Fin n → B → ℂ) (f : Fin n → ℝ) :
    (quad (gram V) (fun i => (f i:ℂ))).re ≤
      (log n / 2 + 5/2) * (gram V).permanent.re * (∑ i, f i^2) := by
  have a := real_mark hn V f
  rw [mark_gram,Fintype.card_fin,base,limitD] at a
  apply le_of_mul_le_mul_left _ (fac_pos n)
  linarith only [a]

end Remainder
