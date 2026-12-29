module
public import E.Light

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable {n A U : ℝ}

def thin (n A U : ℝ) := (n*U+A^2)/n^3

theorem thin_step (h : 100 ≤ n) (u : 0 ≤ U) :
    ((n-1)*((n^2-2*n+2)*U + A^2/16) + ((n^2-7/2*n+4)*A^2 + 4*n*U)) /
      (n-1)^3 / n / n ≤ (1+100/n^2)*thin n A U := by
  have p : 0 < n := by linarith
  have q : 0 < n-1 := by linarith
  have y : n^3*((n-1)*(n^2-2*n+2)+4*n) ≤ (n^2+100)*(n-1)^3*n := by
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg p.le 3),
      mul_le_mul_of_nonneg_right h p.le,pow_pos p 3,p]
  have z : n^3*((n-1)/16 + (n^2-7/2*n+4)) ≤ (n^2+100)*(n-1)^3 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg n),
      mul_le_mul_of_nonneg_right h p.le,pow_pos p 4,pow_pos p 3,h]
  unfold thin
  field_simp
  linarith only [mul_le_mul_of_nonneg_right y u,mul_le_mul_of_nonneg_right z (sq_nonneg A)]

variable {I : Type} [Fintype I] [Nonempty I] {w : I → ℝ}

def blend {I : Type} [Fintype I] (p : Dist I) (f : I → I → ℝ) :=
  avg p (fun i => avg p (f i))

theorem blend_flat (f : I → I → ℝ) :
    blend (flat I) f = (∑ i, ∑ j, f i j) / size I / size I := by
  simp only [blend,flat_sum,← sum_div]

def mergedLight (w : I → ℝ) (i j : I) :=
  thin (size I-1) (mom w 2 - lossMom w 2 i j) (mom w 4 - lossMom w 4 i j)

theorem thin_avg (h : ∀ i, 1 ≤ w i) (l : 100 ≤ size I) :
    blend (flat I) (mergedLight w) ≤ (1+100/size I^2)*thin (size I) (mom w 2) (mom w 4) := by
  rw [blend_flat]
  simp only [mergedLight,thin,← sum_div,sum_add_distrib,← mul_sum]
  apply le_trans _ (thin_step (A:=mom w 2) l
    (show 0 ≤ mom w 4 from sum_nonneg fun _ _ => by positivity))
  have p := size_pos I
  have q : 0 < size I-1 := by linarith
  gcongr
  · exact four_total h
  exact cross_total h
