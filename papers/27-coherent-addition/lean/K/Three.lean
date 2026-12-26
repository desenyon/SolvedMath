module
public import K.Core
public import K.Coordinates
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder

def dual (U : Rect 3 4) : Rect 1 4 :=
  of fun _ i => (pm i:ℂ) * minor U i

theorem gm_three (U V : Rect 3 4) :
    gamma (coeff (compMap core U V)) =
    4 * coeff (compMap core (dual U) (dual V)) 0 0 0 0 := by
  rw [gm_expand,comp_coef]
  simp only [bars_minor,adj_core]
  simp only [bars,transpose_apply,conjTranspose_apply,dual,of_apply,
    star_mul,star_intCast,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun a _ => ?_
  ring

theorem good_three (U V : Rect 3 4) :
    0 ≤ gamma (coeff (compMap core U V)) := by
  rw [gm_three]
  apply mul_nonneg (by norm_num)
  have he : (single 0 0 (1:ℂ) : Sq 1) = 1 := by
    ext i j
    fin_cases i; fin_cases j; simp
  rw [coeff,he]
  exact ((core_pos (PosSemidef.one.mul_mul_conjTranspose_same (dual V)ᴴ)).mul_mul_conjTranspose_same
    (dual U)).diag_nonneg
end Slice
