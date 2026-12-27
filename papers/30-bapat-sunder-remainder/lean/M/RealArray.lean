module
public import M.Normalize

@[expose] public section
noncomputable section
namespace Remainder
open Matrix Finset Modulus Real
open scoped Matrix ComplexConjugate
variable {K : Type} [Fintype K] {n l : ℕ}

def realPart (V : K → D → ℂ) := (gram V).map Complex.re

theorem realPart_psd (V : K → D → ℂ) : (realPart V).PosSemidef := by
  let X : Matrix D K ℝ := Matrix.of fun d i => (V i d).re
  let Y : Matrix D K ℝ := Matrix.of fun d i => (V i d).im
  have e : realPart V = Xᴴ * X + Yᴴ * Y := by
    ext i j
    simp [realPart,Complex.re_sum,mul_apply,Complex.mul_re,X,Y,sum_add_distrib]
  rw [e]
  exact (posSemidef_conjTranspose_mul_self X).add (posSemidef_conjTranspose_mul_self Y)

theorem row_real (z u : ℂ) (a b : ℝ) :
    (∑ d : D, conj (row z a d) * row u b d).im = 0 := by
  simp only [D,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (conj (conj z) * conj u + (conj z * u + conj (a:ℂ) * (b:ℂ))).im = 0
  simp [Complex.mul_im]
  ring

theorem real_array (n l : ℕ) : liftA (realPart (array n l)) = gram (array n l) := by
  ext i j : 1
  apply Complex.ext
  · rfl
  · exact (row_real (phase i) (phase j) (level i) (level j)).symm

theorem array_diag (i : Idx n l) : 0 < realPart (array n l) i i := by
  change 0 < (∑ d : D, conj (array n l i d) * array n l i d).re
  have e (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [Complex.re_sum]
  simp only [e]
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun d => ‖array n l i d‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ 1))
  change 0 < ‖phase i‖^2
  rw [phase_unit]
  norm_num

theorem bReal_lower (h : Scale n l) (hl : tax < log n) : lower n ≤ bReal n := by
  have hn : 1 ≤ n := by have := h.room; omega
  refine any_witness (realPart (array n l)) (realPart_psd _) array_diag (probe n l)
    (probe_pos h hl) hn (card_array h) _ ?_
  have hp : (realPart (array n l)).permanent = (gram (array n l)).permanent.re := by
    rw [←real_array,per_lift,Complex.ofReal_re]
  rw [hp,real_array]
  exact array_large h

end Remainder
