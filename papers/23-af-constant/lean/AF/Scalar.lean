module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace AF
open Real Finset

theorem penalty {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (h : a ≤ s) :
    exp (-(7/8)*(s-a)) ≤ 1 - ((1-a) + (1-1/s))/6 := by
  let x := s-a
  have hx : 0 ≤ x := by unfold x; linarith
  have ht : 0 < 7/8*x+1 := by linarith
  have h1 : 1-a + (1-1/s) ≤ x := by
    have hh : 2-s ≤ 1/s := (le_div_iff₀ hs).mpr (by nlinarith [sq_nonneg (s-1)])
    unfold x; linarith
  have h2 : 1-a + (1-1/s) ≤ 2 := by linarith [show (0:ℝ)<1/s by positivity]
  rw [neg_mul,exp_neg,inv_eq_one_div]
  apply (one_div_le_one_div_of_le ht (add_one_le_exp _)).trans
  rw [div_le_iff₀ ht]
  linarith only [h1,mul_le_mul_of_nonneg_right h2 hx,hx]

theorem tangent_inverse {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    2/s - t/s^2 ≤ 1/t := by
  field_simp
  nlinarith [sq_nonneg (s-t)]

theorem close_penalty {u : ℝ} (h : 0 ≤ u) :
    1-u/6 ≤ exp (-u/16) := by
  linarith [add_one_le_exp (-u/16)]

variable {I J : Type} [Fintype I] [Fintype J]

theorem inv_average (w v : J → ℝ) {s : ℝ} (hs : 0 < s)
    (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (hv : ∀ j, 0 < v j) (he : ∑ j, w j * v j = s) :
    1/s ≤ ∑ j, w j / v j := by
  have hh : ∀ j, w j * (2/s - v j/s^2) ≤ w j / v j := by
    intro j
    apply (mul_le_mul_of_nonneg_left (tangent_inverse hs (hv j)) (hw j)).trans
    rw [← mul_div_assoc,mul_one]
  apply le_trans _ (sum_le_sum (s:=univ) (fun j _ => hh j))
  simp_rw [mul_sub,← mul_div_assoc (w _) (v _),div_eq_mul_inv]
  rw [sum_sub_distrib,← sum_mul,← sum_mul,hw',he]
  field_simp
  linarith

def impurity (a : J → ℝ) := 1 - ∑ j, (a j)^2

theorem select_row [Nonempty I] (a s : I → J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hn : ∀ i, ∑ j, a i j = 1)
    (hs : ∀ i j, 0 < s i j) (hle : ∀ i j, a i j ≤ s i j)
    (he : ∑ i, ∑ j, a i j / s i j ≤ Fintype.card I) :
    ∃ i, (∑ j, a i j * exp (-(7/8)*(s i j - a i j))) ≤
      exp (-impurity (a i)/16) := by
  have hi : ∃ i, ∑ j, a i j / s i j ≤ 1 := by
    by_contra! h
    have g := sum_lt_sum_of_nonempty (univ_nonempty (α:=I)) (fun i _ => h i)
    simp at g
    exact he.not_gt g
  obtain ⟨i,hi⟩ := hi
  have hu : 0 ≤ impurity (a i) := by
    apply sub_nonneg.mpr
    apply le_trans _ (hn i).le
    apply sum_le_sum
    intro j _
    have h := (single_le_sum (fun j _ => ha i j) (mem_univ j)).trans (hn i).le
    nlinarith [ha i j]
  refine ⟨i,?_⟩
  apply le_trans _ (close_penalty hu)
  have hh : ∀ j, a i j * exp (-(7/8)*(s i j - a i j)) ≤
      a i j - ((a i j - (a i j)^2) + (a i j - a i j/s i j))*(1/6) := by
    intro j
    apply (mul_le_mul_of_nonneg_left (penalty (hs i j) (ha i j) (hle i j)) (ha i j)).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum (s:=univ) (fun j _ => hh j)).trans
  rw [sum_sub_distrib,← sum_mul,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hn]
  unfold impurity
  linarith
