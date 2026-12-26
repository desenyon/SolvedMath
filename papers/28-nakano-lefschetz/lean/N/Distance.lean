module
public import N.Positive
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
open scoped ComplexOrder
variable {B C : Form}
abbrev Vec := I → ℝ
abbrev Mat := Matrix I I ℝ

def d2 (z : ℂ) : ℝ := z.re^2 + z.im^2
def cost (B : Form) (i j : I) : ℝ := d2 (B i j) + d2 (B j i)
def dist (B C : Form) : Mat :=
  of fun i j => (C i i).re + (C j j).re -
    2*((B i i).re*(B j j).re + (B i i).im*(B j j).im) +
    cost B i j - (if i=j then 2*(C i i).re else 0)

theorem cost_nonneg (B : Form) (i j : I) : 0 ≤ cost B i j := by
  unfold cost d2; positivity

theorem hollow (B C : Form) (i : I) : dist B C i i = 0 := by
  simp [dist,cost,d2]; ring

theorem symm (B C : Form) (i j : I) : dist B C i j = dist B C j i := by
  by_cases e : i=j
  · rw [e]
  · simp [dist,cost,e,Ne.symm e]; ring

theorem less (h : Positive 1 B C) (i : I) :
    ∑ j, d2 (B j i) < (C i i).re := by
  have ht := (schur h).diag_pos (i:=i)
  rw [Complex.pos_iff] at ht
  have hh := ht.1
  simp only [Matrix.sub_apply,Complex.sub_re,mul_apply,Complex.re_sum,conjTranspose_apply] at hh
  have hs (j : I) : (star (B j i) * B j i).re = d2 (B j i) := by
    simp [d2,Complex.mul_re]; ring
  simp only [hs] at hh
  linarith

theorem dominance (h : Positive 1 B C) (g : Positive 1 Bᴴ C) (i : I) :
    ∑ j, cost B i j < 2*(C i i).re := by
  have he (j : I) : d2 (Bᴴ j i) = d2 (B i j) := by simp [d2]
  have ht := less g i
  simp only [he] at ht
  simp only [cost,sum_add_distrib]
  linarith [less h i]
end Nakano
