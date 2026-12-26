module
public import K.Support
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
variable {m n : ℕ}

def minor (U : Rect 3 4) (i : Fin 4) := (U.submatrix id (drop i)).det

set_option maxHeartbeats 6000000 in
theorem minors (U : Rect 3 4) (Z : Rect 4 3) :
    (U * Z).det = ∑ i, minor U i * (Z.submatrix (drop i) id).det := by
  simp only [minor,det_fin_three,Fin.sum_univ_succ,Fin.sum_univ_zero,mul_apply,submatrix_apply,id_eq]
  norm_num [drop,Fin.succ,Fin.ext_iff]
  ring

end Slice
