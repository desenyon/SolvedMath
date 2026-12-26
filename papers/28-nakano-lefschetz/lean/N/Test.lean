module
public import N.Invert
public import N.Diagonal
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
variable {B C : Form}

theorem twoDiff (B C : Form) (i j : I) (h : i ≠ j) :
    (two 1 C i j - two B Bᴴ i j).re = dist B C i j := by
  simp [two,h,Ne.symm h,dist,cost,d2,Complex.mul_re]
  ring

theorem test (B C : Form) (x y : Vec) :
    (lef 1 B C (diagonal fun i => ↑(x i)) (diagonal fun i => ↑(y i))).re =
    ∑ b : I, x b * ∑ k : Fin 3, y (cut b k) *
        dist B C (cut b (cut k 0)) (cut b (cut k 1)) := by
  have h : ∀ b : I, ∀ k : Fin 3, cut b (cut k 0) ≠ cut b (cut k 1) := by decide +kernel
  have re_mul (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by simp [Complex.mul_re]
  simp only [lef_apply,diag_top,←sum_sub_distrib,←mul_sub,Complex.re_sum,re_mul,
    twoDiff B C _ _ (h _ _)]

set_option maxHeartbeats 1000000 in
theorem product (W : Mat) (hw : ∀ i j, W i j = W j i) (x : Vec) (i : I) :
    (reflect W *ᵥ x) i =
    ∑ b : I, x b * ∑ k : Fin 3, (Pi.single i (1:ℝ) : Vec) (cut b k) *
        W (cut b (cut k 0)) (cut b (cut k 1)) := by
  fin_cases i <;>
    norm_num [reflect,mulVec,dotProduct,Fin.sum_univ_succ,cut,Pi.single_apply] <;>
    simp only [hw 2 0, hw 2 1, hw 1 0] <;> ring

theorem diagonal_zero (h : Positive 1 B C) (g : Positive 1 Bᴴ C)
    (x : Vec) (hx : lef 1 B C (diagonal fun i => ↑(x i)) = 0) : x = 0 := by
  by_contra ne
  apply nonsing h g
  rw [←switch]
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨x,ne,?_⟩
  funext i
  rw [product _ (symm B C), ←test,hx]
  simp
end Nakano
