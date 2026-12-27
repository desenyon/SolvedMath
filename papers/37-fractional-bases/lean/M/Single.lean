module
public import M.Spare

@[expose] public section
noncomputable section
namespace Bases
open Finset Modulus Sum Equiv
open scoped ComplexConjugate
variable {D J : Type} [Fintype D] [DecidableEq J] [Fintype J]
  {x y z : D → ℂ}

def diagonal (w : D → ℂ) (G : (J → D) → ℂ) (j : J) (t : Unit ⊕ J → D) :=
  let f := project blocks (separate (word (one w)) G)
  conj (f t) * f (t ∘ step (some ((),j)))

theorem middle_id (h : Middle x y z) (a : Bool) (j : J) (G : (J → D) → ℂ)
    (t : Unit ⊕ J → D) :
    let f := project blocks (separate (word (two x y)) G)
    ∑ d, conj (f (put a t d)) * f (put a t d ∘ step (some (a,j))) =
      ((overlap x y * (2+2*overlap x y):ℝ):ℂ) * diagonal z G j t +
      ((1-overlap x y:ℝ):ℂ) * (diagonal x G j t + diagonal y G j t) := by
  dsimp only
  simp only [put_swap,project_put,diagonal,project_single,map_mul]
  let u := t ∘ step (some ((),j))
  have e := h.split (t (inl ())) (u (inl ()))
  let A := conj (project id G (t ∘ inr))
  let B := project id G (u ∘ inr)
  have eq (d : D) :
      conj (pairFun x y (t (inl ())) d) * A * (pairFun x y (u (inl ())) d * B) =
      conj (pairFun x y (t (inl ())) d) * pairFun x y (u (inl ())) d * (A*B) := by ring
  change (∑ d, conj (pairFun x y (t (inl ())) d) * A * (pairFun x y (u (inl ())) d * B)) = _
  simp only [eq,←sum_mul,e]
  unfold A B u
  ring

def term (w : D → ℂ) (G : (J → D) → ℂ) (j : J) :=
  part (separate (word (one w)) G) (step (some ((),j)))

theorem part_two (h : Middle x y z) (a : Bool) (j : J) (G : (J → D) → ℂ) :
    part (separate (word (two x y)) G) (step (some (a,j))) =
      (overlap x y * (2+2*overlap x y)) * term z G j +
      (1-overlap x y) * (term x G j + term y G j) := by
  let f := project blocks (separate (word (two x y)) G)
  let T := fun w => ∑ t, diagonal w G j t
  have hh : (∑ t, conj (f t) * f (t ∘ step (some (a,j)))) =
      ((overlap x y * (2+2*overlap x y):ℝ):ℂ) * T z +
      ((1-overlap x y:ℝ):ℂ) * (T x + T y) := by
    rw [←Equiv.sum_comp (pack (J:=J) a),Fintype.sum_prod_type]
    unfold T
    rw [←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun t _ => middle_id h a j G t
  have e := congrArg Complex.re hh
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at e
  exact e

theorem swap_bound [Nonempty D] (h : Middle x y z) (lo : 99/100 ≤ overlap x y)
    (hi : overlap x y ≤ 1) (a : Bool) (j : J) (G : (J → D) → ℂ) :
    (1+overlap x y ^ 2) * term z G j ≤
      part (separate (word (two x y)) G) (step (some (a,j))) := by
  have ht (u : D → ℂ) : 0 ≤ term u G j := part_pos _ _ _
  rw [part_two h]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (by nlinarith) (ht _))
    (mul_nonneg (sub_nonneg.mpr hi) (add_nonneg (ht _) (ht _)))

theorem part_none {I : Type} [Fintype I] [DecidableEq I]
    (V : I → D → ℂ) (W : J → D → ℂ) :
    part (separate (word V) (word W)) (step none) =
      (Fintype.card (Perm I × Perm J):ℝ) *
        ((gram V).permanent.re*(gram W).permanent.re) := by
  let F := separate (word V) (word W)
  have h := pull blocks F (project blocks F) (block_inv _ _)
  rw [show F = separate (word V) (word W) from rfl] at h
  have he : pairingSum (separate (word V) (word W)) (project blocks (separate (word V) (word W))) =
      (gram V).permanent*(gram W).permanent := by
    rw [factor_project,factor_pairing,gram_sum,gram_sum]
    rfl
  rw [he] at h
  have e := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,(gram_real V).1,zero_mul,
    sub_zero] at e
  exact e

theorem two_perm (hx : normalized x) (hy : normalized y) :
    (gram (two x y)).permanent.re = 1 + overlap x y ^ 2 := by
  have hne : (1 : Perm Bool) ≠ swap false true := by
    intro e; have := Equiv.congr_fun e false; simp at this
  have hu : (univ : Finset (Perm Bool)) = {1,swap false true} := by
    symm
    apply eq_univ_of_card
    simp [hne,Fintype.card_perm]
  have he : (gram (two x y)).permanent = dot x x * dot y y + dot x y * dot y x := by
    simp [Matrix.permanent,hu,hne,two,dot]
    ring
  rw [he,show dot x x = 1 from hx,show dot y y = 1 from hy,dot_rev x y,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,one_mul,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  rfl

theorem one_perm (hz : normalized z) : (gram (one z)).permanent.re = 1 := by
  rw [Matrix.permanent_unique,show gram (one z) default default = 1 from hz, Complex.one_re]

end Bases
