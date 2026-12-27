module
public import M.Four
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset Complex
open scoped ComplexConjugate

variable {I D : Type} [Fintype D]

def blk (A : Matrix (I × Bool) (I × Bool) ℂ) (i j : I) :=
  A.submatrix (fun k => (i,k)) (fun k => (j,k))

def outerP (A : Matrix (I × Bool) (I × Bool) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => (blk A i j).permanent

def modulusP (A : Matrix (I × Bool) (I × Bool) ℂ) : Matrix I I ℝ :=
  Matrix.of fun i j => ‖outerP A i j‖

def frame (V : I × Bool → D → ℂ) :=
  ∀ i : I, blk (gram V) i i = 1

variable (V : I × Bool → D → ℂ)

omit [Fintype D] in
theorem outerP_expr (A : Matrix (I × Bool) (I × Bool) ℂ) (i j : I) :
    outerP A i j =
      A (i,false) (j,false)*A (i,true) (j,true) +
      A (i,false) (j,true)*A (i,true) (j,false) := bool_perm _

theorem mirror {K : Type} (W : K → D → ℂ) (i j : K) :
    gram W i j = conj (gram W j i) := by
  simp only [gram_apply,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

def binaryLift (i : I) (z : D × D) :=
  (V (i,false) z.1 * V (i,true) z.2 + V (i,true) z.1 * V (i,false) z.2) / (Real.sqrt 2:ℝ)

theorem twoTensor (i j : I) : gram (binaryLift V) i j = outerP (gram V) i j := by
  have hs : (↑(Real.sqrt 2):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [outerP_expr,gram_apply,Fintype.sum_prod_type]
  have sym (g : D → D → ℂ) : (∑ x, ∑ y, g x y) = ∑ x, ∑ y, (g x y + g y x)/2 := by
    simp only [←sum_div,sum_add_distrib]
    rw [sum_comm (f:=fun x y => g y x)]; ring
  simp only [gram_apply,map_div₀,map_add,map_mul,conj_ofReal,binaryLift]
  simp only [sum_mul,mul_sum,←sum_add_distrib]
  conv_rhs => rw [sym]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have he : (↑(Real.sqrt 2):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  field_simp
  rw [hs]
  ring

theorem outerP_gram : outerP (gram V) = gram (binaryLift V) :=
  Matrix.ext fun i j => (twoTensor V i j).symm

theorem mod_sym (i j : I) : modulusP (gram V) i j = modulusP (gram V) j i := by
  change ‖outerP _ _ _‖ = ‖outerP _ _ _‖
  rw [outerP_gram,mirror (binaryLift V) i j,RCLike.norm_conj]

theorem gram_diag {K : Type} (W : K → D → ℂ) (i : K) :
    (gram W i i).re = ∑ d, ‖W i d‖^2 := by
  rw [gram_apply,re_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_comm,mul_conj,ofReal_re,normSq_eq_norm_sq]

theorem gram_entry {K : Type} (W : K → D → ℂ) (i j : K)
    (hi : gram W i i = 1) (hj : gram W j j = 1) :
    ‖gram W i j‖ ≤ 1 := by
  rw [gram_apply]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul,RCLike.norm_conj]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun d => ‖W i d‖) (fun d => ‖W j d‖)
  rwa [←gram_diag,←gram_diag,hi,hj,one_re,Real.sqrt_one,one_mul] at h

variable {V}

theorem outer_diag (h : frame V) (i : I) : outerP (gram V) i i = 1 := by
  change (blk _ _ _).permanent = 1
  rw [h i,permanent_one]

theorem mod_diag (h : frame V) (i : I) : modulusP (gram V) i i = 1 := by
  change ‖outerP _ _ _‖ = _
  rw [outer_diag h,norm_one]

theorem mod_le (h : frame V) (i j : I) : modulusP (gram V) i j ≤ 1 := by
  change ‖outerP _ _ _‖ ≤ _
  rw [outerP_gram]
  exact gram_entry _ _ _ ((twoTensor V i i).trans (outer_diag h i))
    ((twoTensor V j j).trans (outer_diag h j))

end Modulus
