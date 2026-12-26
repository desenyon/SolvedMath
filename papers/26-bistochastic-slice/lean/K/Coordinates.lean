module
public import K.Expand
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
variable {m n : ℕ}

def bars (U : Rect m n) : Rect m n := Uᴴᵀ

theorem comp_coef (H : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) (a b i j : Fin m) :
    coeff (compMap H U V) a b i j =
      ∑ s, bars U j s * ∑ r, U i r * ∑ y, V b y * ∑ x, bars V a x * coeff H x y r s := by
  change (U * H (Vᴴ * single a b (1:ℂ) * (Vᴴ)ᴴ) * Uᴴ) i j = _
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [expand,mul_sum,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [mul_sum,sum_mul,bars,transpose_apply,sand_single,conjTranspose_apply,star_star]
  apply sum_congr rfl
  intro x _
  ring

theorem gm_expand (H : Sq 4 →ₗ[ℂ] Sq 4) (U V : Rect 3 4) :
    gamma (coeff (compMap H U V)) =
      ∑ j, minor (bars U) j * ∑ i, minor U i * ∑ b, minor V b * ∑ a, minor (bars V) a *
      gamma (fun x y r s : I => coeff H (drop a x) (drop b y) (drop i r) (drop j s)) := by
  rw [show coeff (compMap H U V) = _ from
      funext fun x => funext fun y => funext fun r => funext (comp_coef H U V x y r)]
  simp_rw [exp4,exp3,exp2,exp1]

theorem bars_minor (U : Rect 3 4) (i : J) : minor (bars U) i = star (minor U i) := by
  rw [minor,minor,← det_conjTranspose,← det_transpose ((U.submatrix id (drop i))ᴴ)]
  rfl

end Slice
