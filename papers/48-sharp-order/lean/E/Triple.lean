module
public import E.Score
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def bil (A : Arr F (n+2) n) (x y : V F (n+2)) := pm (add x (add y A))

theorem bil_flip (A : Arr F (n+2) n) (x y : V F (n+2)) : bil A x y = bil A y x :=
  minor_flip A x y id

theorem bil_sum (A : Arr F (n+2) n) (x y z : V F (n+2)) (b c : F) :
    bil A x (b • z + c • y) = b * bil A x z + c * bil A x y := by
  rw [bil_flip,bil_flip A x z,bil_flip A x y]
  simp only [bil,laplace (add _ (add x A)),add_zero,add_succ,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

variable [Fintype F]

theorem triple_x (A : Arr F (n+2) n) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (y z : V F (n+2)) :
    av (fun x => score (a * bil A y z + (b * bil A x z + c * bil A x y))) =
      ind (Bad (add (b • z + c • y) A)) * score (bil A y y) := by
  simp only [← bil_sum]
  let w := b • z + c • y
  unfold bil
  rw [score_linear _ (linear_pm (add w A)),fill]
  by_cases h : Bad (add w A)
  · have t : b * bil A y z + c * bil A y y = 0 := (bil_sum A y y z b c).symm.trans ((fill _).mpr h y)
    have eq : a * bil A y z = (-(a*c)/b) * bil A y y := by
      field_simp
      linear_combination t
    change ind _ * score (a * bil A y z) = _
    rw [eq,score_smul _ _ (by exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hc)) hb)]
    rfl
  change ind (Bad (add w A)) * _ = ind (Bad (add w A)) * _
  rw [no h,zero_mul,zero_mul]

theorem shift_beta (A : Arr F (n+2) n) (u : V F (n+2)) {b : F} (hb : b ≠ 0) :
    av (fun z => ind (Bad (add (b • z + u) A))) = av (fun v => ind (Bad (add v A))) := by
  let e : Perm (V F (n+2)) := (Equiv.piCongrRight (fun _ => Equiv.mulLeft₀ b hb)).trans
    (Equiv.addRight u)
  exact (av_via e (fun v => ind (Bad (add v A)))).symm

def triangle (A : Arr F (n+2) n) (a b c : F) :=
  av (fun x => av (fun y => av (fun z =>
    score (a * bil A y z + (b * bil A x z + c * bil A x y)))))

theorem triple_eq (A : Arr F (n+2) n) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    triangle A a b c =
    av (fun v => ind (Bad (add v A))) * av (fun y => score (bil A y y)) := by
  unfold triangle
  rw [av_swap,← av_mul]
  apply av_eq
  intro y
  rw [av_swap]
  simp only [triple_x A ha hb hc,av_rmul,shift_beta _ _ hb]

theorem diag_score (odd : (2:F) ≠ 0) (A : Arr F (n+2) n) (h : ¬Bad A) :
    av (fun y => score (bil A y y)) ≤ 1/size F := by
  have u := repeat_bound odd (d:=2) rfl h
  simp only [square_bad] at u
  rw [score_avg]
  have q := size_pos F
  have w : 0 < size F-1 := by linarith [size_ge F]
  apply le_trans (b:=(size F * cap (size F) 2 - 1)/(size F-1))
  · exact div_le_div_of_nonneg_right (sub_le_sub
      (mul_le_mul_of_nonneg_left u q.le) (le_refl _)) w.le
  apply le_of_eq
  unfold cap
  push_cast
  field_simp
  ring

theorem triple_bound (odd : (2:F) ≠ 0) (A : Arr F (n+2) n) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    triangle A a b c ≤ (1/size F)*av (fun v => ind (Bad (add v A))) + ind (Bad A) := by
  by_cases h : Bad A
  · rw [yes h]
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg
      (one_div_nonneg.mpr (size_pos F).le) (av_nonneg fun _ => ind_nonneg _)))
    exact av_bound fun _ => av_bound fun _ => av_bound fun _ => score_le _
  rw [no h,_root_.add_zero,triple_eq A ha hb hc,mul_comm]
  exact mul_le_mul_of_nonneg_right (diag_score odd A h) (av_nonneg fun _ => ind_nonneg _)
