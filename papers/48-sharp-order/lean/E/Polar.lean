module
public import E.Triple

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
abbrev Form (F : Type) (n : ℕ) := V F n → V F n → F

structure Polar (B : Form F n) : Prop where
  sym : ∀ x y, B x y = B y x
  lin : ∀ x y z a, B x (y + a • z) = B x y + a * B x z

theorem bilPolar (A : Arr F (n+2) n) : Polar (bil A) := by
  refine ⟨bil_flip A, fun x y z a => ?_⟩
  simpa using bil_sum A x z y 1 a

namespace Polar
variable {B : Form F n} (h : Polar B)
include h
theorem plus (x y z : V F n) : B x (y+z) = B x y+B x z := by
  simpa using h.lin x y z 1

theorem zero (x : V F n) : B x 0 = 0 := by
  simpa using h.plus x 0 0

theorem smul (x y : V F n) (a : F) : B x (a • y) = a * B x y := by
  simpa only [h.zero,zero_add] using h.lin x 0 y a

theorem sub (x y z : V F n) : B x (y-z) = B x y-B x z := by
  simpa [sub_eq_add_neg] using h.lin x y z (-1)

theorem left (x y z : V F n) (a : F) : B (y+a • z) x = B y x+a * B z x := by
  rw [h.sym,h.lin,h.sym x y,h.sym x z]

theorem change (x y : V F n) :
    B (x+y) (x+y) - B x x = B y y + 2 * B y x := by
  rw [h.plus,h.sym _ x,h.sym (x+y) y,h.plus,h.plus,h.sym x y]
  ring
end Polar

def NullAt (B : Form F n) (x : V F n) := ∀ y, B y x = 0

variable [Fintype F]
def sig (s t : F) := size F * ind (t=s) - 1

theorem sig_inner (x y : F) :
    av (fun t => sig x t * sig y t) = (size F-1)*score (x-y) := by
  have eq (t : F) : sig x t * sig y t =
      size F ^2 * ind (t=x) * ind (x-y=0) - size F * ind (t=x) -
        size F * ind (t=y) + 1 := by
    unfold sig
    by_cases h : t=x
    · subst t
      rw [sub_eq_zero]
      by_cases e : x=y <;> simp [ind,e] <;> ring
    rw [no h]
    ring
  simp only [eq,av_add,av_sub,av_const,av_rmul,av_mul,av_one]
  rw [score,mul_div_cancel₀ _ (by linarith [size_ge F] : size F - 1 ≠ 0)]
  have p := size_pos F
  field_simp
  ring

theorem score_sq {X : Type} [Fintype X] [Nonempty X] (f : X → F) :
    (av (fun x => score (f x)))^2 ≤ av (fun x => av (fun y => score (f x-f y))) := by
  let r := av (fun x => score (f x))
  let g (t : F) := av (fun x => sig (f x) t)
  have h : 2*r*av (fun t => g t * sig 0 t) ≤
      av (fun t : F => g t * g t) + r^2 * av (fun t : F => sig 0 t * sig 0 t) := by
    rw [← av_mul (2*r),← av_mul (r^2),← av_add]
    exact av_le fun t => by nlinarith [sq_nonneg (g t - r*sig 0 t)]
  have a : av (fun t => g t * sig 0 t) = (size F-1)*r := by
    unfold g
    simp only [← av_rmul]
    rw [av_swap]
    simp only [sig_inner,sub_zero,av_mul,r]
  have b : av (fun t => g t * g t) =
      (size F-1) * av (fun x => av (fun y => score (f x-f y))) := by
    simp only [g,av_times]
    rw [av_swap,← av_mul]
    apply av_eq
    intro x
    rw [av_swap]
    simp only [sig_inner,av_mul]
  rw [a,b,sig_inner,sub_zero,score_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < size F - 1 by linarith [size_ge F])
  change _ * r^2 ≤ _
  linarith

theorem quadratic_bias (odd : (2:F) ≠ 0) {B : Form F n} (h : Polar B)
    (f : V F n → F) (hf : ∀ x y, f (x+y)-f x = f y + 2 * B y x) :
    (av (fun x => score (f x)))^2 ≤ av (fun y => ind (NullAt B y)) := by
  apply (score_sq f).trans
  rw [av_swap]
  have u (x : V F n) : av (fun z => score (f z - f x)) =
      av (fun y => score (f y + 2*B y x)) := by
    rw [av_via (Equiv.addLeft x)]
    exact av_eq fun y => congrArg score (hf x y)
  simp_rw [u]
  rw [av_swap]
  apply av_le
  intro y
  have l (x z : V F n) (a : F) : 2 * B y (x+a • z) = 2 * B y x + a * (2 * B y z) := by
    rw [h.lin];ring
  rw [score_linear (fun x => 2*B y x) l]
  have e : (∀ x, 2 * B y x = 0) ↔ NullAt B y := by
    unfold NullAt
    exact forall_congr' fun x => by rw [h.sym,mul_eq_zero]; simp [odd]
  rw [e]
  exact mul_le_of_le_one_right (ind_nonneg _) (score_le _)
