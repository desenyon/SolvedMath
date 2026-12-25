module
public import Mixed.Basis
public import Mixed.Row

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Equiv Equiv.Perm Finset Polynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem chop_det (i : I) (M : Sq I) : (chop i M).det = M.adjugate i i := by
  rw [adjugate_apply,det_apply',det_apply']
  apply Fintype.sum_of_injective (fun τ : Perm (Gone i) => ofSubtype τ) ofSubtype_injective
  · intro τ ht
    have hn : τ.symm i ≠ i := fun h => outside_perm ht (by have hh := τ.apply_symm_apply i; rwa [h] at hh)
    rw [← Finset.mul_prod_erase _ _ (mem_univ (τ.symm i)),τ.apply_symm_apply,
      updateRow_self,Pi.single_eq_of_ne hn,zero_mul,mul_zero]
  intro τ
  have ef : ofSubtype τ i = i := ofSubtype_apply_of_not_mem τ (by simp)
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),ef,updateRow_self,Pi.single_eq_same,one_mul]
  rw [Finset.prod_subtype (univ.erase i) (p := fun j => j ≠ i) (F := inferInstance) (by simp)]
  rw [sign_ofSubtype]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [ofSubtype_apply_coe,updateRow_ne (τ j).property]
  rfl

variable {U V : Sq I}

theorem orth_det (h : Orth U) : U.det * U.det = 1 := by
  have he := congrArg Matrix.det h.rev
  rwa [det_mul,det_transpose,det_one] at he

theorem orth_adj (h : Orth U) : U.adjugate = U.det • Uᵀ := by
  calc
    _ = Uᵀ * (U * U.adjugate) := by rw [← Matrix.mul_assoc,show Uᵀ * U = 1 from h,one_mul]
    _ = _ := by rw [mul_adjugate,Matrix.mul_smul,mul_one]

theorem rep_adj (h : Orth U) (a : I → ℝ) :
    (rep U a).adjugate = rep U (fun k => ∏ j ∈ univ.erase k, a j) := by
  rw [rep,adjugate_mul_distrib,adjugate_mul_distrib,orth_adj h.tr,orth_adj h,
    transpose_transpose,det_transpose,adjugate_diagonal,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,smul_smul,orth_det h,one_smul,rep,Matrix.mul_assoc]

def gen (M : Sq I) (x : ℝ) := (1 : Sq I) + (x-1) • M

theorem gen_rep (h : Orth U) (a : I → ℝ) (x : ℝ) :
    gen (rep U a) x = rep U (fun j => 1 - a j + a j * x) := by
  have he : (fun j => 1 - a j + a j * x) = fun j => 1 + ((x-1) • a) j := by
    funext j; simp; ring
  rw [he,gen,rep,rep,← diagonal_add,diagonal_one,diagonal_smul,mul_add,add_mul,
    mul_one,h.rev,Matrix.mul_smul,Matrix.smul_mul]

theorem det_gen (h : Orth U) (a : I → ℝ) (x : ℝ) :
    (gen (rep U a) x).det = eval x (law a univ) := by
  rw [gen_rep h,rep,det_mul,det_mul,det_diagonal,det_transpose]
  simp only [law,eval_prod,eval_add,eval_C,eval_mul,eval_X]
  rw [mul_right_comm,orth_det h,one_mul]

omit [Fintype I] in
theorem chop_gen (i : I) (M : Sq I) (x : ℝ) :
    gen (chop i M) x = chop i (gen M x) := by
  simp only [gen,chop,submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply]
  rw [submatrix_one _ Subtype.val_injective]

omit [DecidableEq I] in
theorem avg_sum (p : I → ℝ[X]) (f : ℕ → ℝ) :
    avg (∑ i, p i) f = ∑ i, avg (p i) f := by
  classical
  suffices ∀ s : Finset I, avg (∑ i ∈ s, p i) f = ∑ i ∈ s, avg (p i) f from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,avg_add_poly,ih]

theorem compress (h : Orth U) (a : I → ℝ) (i : I)
    {W : Sq (Gone i)} {b : Gone i → ℝ} (hW : Orth W)
    (he : chop i (rep U a) = rep W b) :
    value b univ = value a univ - ∑ k, U i k ^ 2 * drop a univ k := by
  have ep : law b univ = ∑ k, U i k ^ 2 • law a (univ.erase k) := by
    apply Polynomial.funext
    intro x
    rw [← det_gen hW b,← he,chop_gen,chop_det,gen_rep h,rep_adj h,rep,Matrix.mul_apply,
      Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal,transpose_apply,eval_smul,law,eval_prod,eval_add,eval_mul,
      eval_C,eval_X,smul_eq_mul]
    ring
  rw [value,ep,avg_sum]
  simp only [avg_smul,drop,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.weight,one_mul]
  unfold value
  ring

end Mixed
