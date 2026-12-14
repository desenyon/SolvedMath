import Frontiers.Principal
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! Positive definiteness in the signed determinant lemma. -/
noncomputable section
namespace Ice
open Finset Real Matrix Stars
section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem signed_pos (A B : Matrix V V ℝ) (d : V → ℝ)
    (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, A i j ≤ d i)
    (sym : ∀ i j, B i j = B j i)
    (support : ∀ i j, |B i j| = A i j) :
    (1 - normAdj B d).PosDef := by
  have h : (normAdj B d).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,normAdj,of_apply,sym j i,mul_comm (scale (d i))]
  have a (i j) : |normAdj B d i j| = normAdj A d i j := by
    simp only [normAdj,of_apply,abs_div,support,abs_of_pos
      (mul_pos (scalePos (hd i)) (scalePos (hd j)))]
  have gap (y : V → ℝ) : (∑ i, y i ^2 / (1+d i^2)) ≤
      ∑ i, y i * (y i - (normAdj B d *ᵥ y) i) := by
    have b := normGap A d hd ha (fun i j => (support i j) ▸ abs_nonneg (B i j)) row (fun i => |y i|)
    simp only [sq_abs] at b
    refine b.trans (sum_le_sum fun i _ => ?_)
    simp only [mul_sub, ← sq,sq_abs,sub_le_sub_iff_left,mulVec,dotProduct,mul_sum]
    apply sum_le_sum;intro j _
    simpa only [abs_mul,a] using le_abs_self (y i * (normAdj B d i j * y j))
  refine ⟨isHermitian_one.sub h,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rw [sub_mulVec,one_mulVec]
  simp only [dotProduct,Pi.star_apply,star_trivial,Pi.sub_apply]
  refine lt_of_lt_of_le ?_ (gap x)
  exact sum_pos' (fun j _ => by positivity) ⟨i,mem_univ _,div_pos (sq_pos_of_ne_zero hi) (by positivity)⟩

end

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Host V E)
theorem principal_pos (hd : ∀ i, 0 < degree G i) (S : Finset V) (σ : V → V → ℝ)
    (sym : ∀ i j, σ i j = σ j i) (unit : ∀ i j, |σ i j| = 1) :
    let d := fun i : S => D G i.val
    let B := normAdj (signedPart G S σ) d
    (1-B).PosDef := by
  let A : Matrix S S ℝ := Matrix.of fun i j => Palette.adjacent G i.val j.val
  refine signed_pos A _ _ ?_ (fun i j => adj_sym G i j)
    (fun i => adj_degree G S i) ?_ ?_
  · intro i; unfold D;exact_mod_cast (show 1 ≤ degree G i from hd i)
  · intro i j;simp only [signedPart,of_apply,sym i.val j.val,adj_sym G i.val j.val]
  · intro i j;simp only [A,signedPart,of_apply,abs_mul,unit,one_mul,Palette.adjacent];split <;> norm_num
end Ice
