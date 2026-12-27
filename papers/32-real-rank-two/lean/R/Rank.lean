module
public import R.Words
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real
@[expose] public section
noncomputable section
namespace Plane
open Matrix Real
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
omit [Fintype I] [DecidableEq I] in
theorem symm (ha : A.PosSemidef) (i j : I) : A i j = A j i := by
  simpa using (ha.1.apply j i)

def residue (A : Matrix I I ℝ) (o i j : I) := A o o*A i j-A o i*A o j

omit [Fintype I] [DecidableEq I] in
theorem res_diag (ha : A.PosSemidef) (o i : I) : 0 ≤ residue A o i i := by
  have h := (ha.submatrix ![o,i]).det_nonneg
  rw [det_fin_two] at h
  change 0 ≤ A o o*A i i - A o i*A i o at h
  rw [symm ha i o] at h; exact h

theorem small_rank {B : Matrix (Fin 3) (Fin 3) ℝ} (h : B.rank ≤ 2) : B.det = 0 := by
  by_contra hn
  rw [rank_of_det_ne_zero hn,Fintype.card_fin] at h
  omega

omit [DecidableEq I] in
theorem res_minor (ha : A.PosSemidef) (hr : A.rank ≤ 2) (o i j k : I) :
    residue A o i j * residue A o k k = residue A o i k * residue A o j k := by
  have h := small_rank ((rank_submatrix_le A ![o,i,k] ![o,j,k]).trans hr)
  rw [det_fin_three] at h
  simp [submatrix_apply] at h
  rw [symm ha i o,symm ha k o,symm ha k j] at h
  unfold residue
  linear_combination A o o*h

omit [DecidableEq I] in
theorem res_gram (ha : A.PosSemidef) (hr : A.rank ≤ 2) (o : I) :
    ∃ b : I → ℝ, b o = 0 ∧ ∀ i j, residue A o i j = b i*b j := by
  by_cases h : ∃ k, 0 < residue A o k k
  · obtain ⟨k,hk⟩ := h
    refine ⟨fun i => residue A o i k/√(residue A o k k),by simp [residue],?_⟩
    intro i j
    rw [div_mul_div_comm,←sq,sq_sqrt hk.le,eq_div_iff hk.ne']
    exact res_minor ha hr o i j k
  push Not at h
  refine ⟨fun _ => 0,rfl,?_⟩
  intro i j
  have m := res_minor ha hr o i i j
  have e := le_antisymm (h j) (res_diag ha o j)
  rw [e,mul_zero] at m
  nlinarith

omit [DecidableEq I] in
theorem rank_factor (ha : A.PosSemidef) (hr : A.rank ≤ 2) (o : I) (hp : 0 < A o o) :
    ∃ a b, A = gram2 a b ∧ b o = 0 := by
  obtain ⟨b,hb,he⟩ := res_gram ha hr o
  refine ⟨fun i => A o i/√(A o o),fun i => b i/√(A o o),?_,by simp [hb]⟩
  ext i j
  simp only [gram2,of_apply,div_mul_div_comm,←sq,sq_sqrt hp.le,←he,←add_div,
    eq_div_iff hp.ne',residue]
  ring

omit [DecidableEq I] in
theorem gram_rank (a b : I → ℝ) : (gram2 a b).PosSemidef ∧ (gram2 a b).rank ≤ 2 := by
  let U : Matrix Bool I ℝ := Matrix.of fun c i => slot a b i c
  have h : gram2 a b = Uᴴ * U := by
    ext i j
    simp [gram2,U,mul_apply,slot]
  rw [h]
  exact ⟨posSemidef_conjTranspose_mul_self U,(rank_mul_le_left _ _).trans
    (rank_le_card_width _ |>.trans (by simp))⟩
end Plane
