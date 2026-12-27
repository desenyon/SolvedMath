module
public import M.Factors
public import Mathlib.LinearAlgebra.Matrix.IsDiag

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset
open scoped ComplexConjugate

variable {K D I : Type} [Fintype D]

def stretch (V : K → D → ℂ) (r : K → ℝ) (i : K) (d : D) := (r i:ℂ) * V i d

theorem stretched (V : K → D → ℂ) (r : K → ℝ) (i j : K) :
    gram (stretch V r) i j = ((r i:ℂ)*r j) * gram V i j := by
  simp only [gram_apply,stretch,map_mul,Complex.conj_ofReal,mul_sum]
  apply sum_congr rfl
  intro d _
  ring

def splitBlocks (A : Matrix (I × Bool) (I × Bool) ℂ) :=
  ∀ i j : I, i ≠ j → blk A i j = 0

def pairScale (r : I × Bool → ℝ) (i : I) := r (i,false)*r (i,true)

variable {V : I × Bool → D → ℂ} {r : I × Bool → ℝ}

theorem block_stretched (V : I × Bool → D → ℂ) (r : I × Bool → ℝ) (i j : I) :
    outerP (gram (stretch V r)) i j =
      ((pairScale r i:ℂ)*pairScale r j) * outerP (gram V) i j := by
  rw [outerP_expr,outerP_expr]
  simp only [stretched,pairScale,Complex.ofReal_mul]
  ring

theorem modulus_stretched (hr : ∀ k, 0 < r k) (V : I × Bool → D → ℂ) (i j : I) :
    modulusP (gram (stretch V r)) i j =
      (pairScale r i * pairScale r j) * modulusP (gram V) i j := by
  have hp (i : I) : 0 < pairScale r i := mul_pos (hr _) (hr _)
  change ‖outerP _ _ _‖ = _ * ‖outerP _ _ _‖
  rw [block_stretched,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hp _),abs_of_pos (hp _)]

variable [DecidableEq I]
theorem separation_iff (hr : ∀ k, 0 < r k) (h : frame (stretch V r)) :
    splitBlocks (gram V) ↔ gram (stretch V r) = 1 := by
  classical
  constructor
  · intro hs
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    by_cases he : i = j
    · subst j; rw [h.entry,one_apply]; simp
    have hz : gram V (i,a) (j,b) = 0 := congrFun (congrFun (hs i j he) a) b
    rw [stretched,hz,mul_zero,one_apply_ne (fun e => he (congrArg Prod.fst e))]
  intro he i j hn
  ext a b : 1
  have e := congrFun (congrFun he (i,a)) (j,b)
  rw [stretched,one_apply_ne (fun e => hn (congrArg Prod.fst e))] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr _).ne')
    (Complex.ofReal_ne_zero.mpr (hr _).ne'))

omit [DecidableEq I] in
theorem normalizer (hd : ∀ i, (blk (gram V) i i).IsDiag)
    (hp : ∀ k, 0 < (gram V k k).re) :
    ∃ r, (∀ k, 0 < r k) ∧ frame (stretch V r) := by
  let r := fun k => (Real.sqrt (gram V k k).re)⁻¹
  refine ⟨r,fun k => inv_pos.mpr (Real.sqrt_pos.mpr (hp k)),?_⟩
  intro i
  ext a b : 1
  change gram _ (i,a) (i,b) = _
  rw [stretched]
  by_cases h : a = b
  · subst b
    let k := (i,a)
    have e : r k * r k * (gram V k k).re = 1 := by
      unfold r
      rw [←mul_inv,Real.mul_self_sqrt (hp k).le,inv_mul_cancel₀ (hp k).ne']
    rw [one_apply_eq]
    conv_lhs => arg 2; rw [diagonal_real V]
    exact_mod_cast e
  have hz : gram V (i,a) (i,b) = 0 := hd i h
  rw [hz,mul_zero,one_apply_ne h]

end Modulus
