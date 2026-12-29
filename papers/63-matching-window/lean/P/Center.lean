module
public import P.Coupling

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical

variable {n : ℕ} {D : Data} {B u v : ℝ} {w : Fin n → ℝ}

def ratioJ (D : Data) (w : Fin n → ℝ) := D.N*singles w/(size (Fin n))^2
def surplus (u : ℝ) := max 0 (u-1)
def risk (D : Data) (B : ℝ) (w : Fin n → ℝ) := B*(surplus (ratioJ D w))^2
def fluct (D : Data) (B : ℝ) (w : Fin n → ℝ) (i : Fin n) :=
  2*B*surplus (ratioJ D w)*(D.N/(size (Fin n)-1)^2)*(singles w/size (Fin n)-ind (w i=1))

def shift {I : Type} (f : I → ℝ) (i j : I) := if i=j then 0 else f i+f j

theorem fluct_mean (D : Data) (B : ℝ) (w : Fin n → ℝ) : ∑ i, fluct D B w i = 0 := by
  by_cases h : n=0
  · subst n;simp
  have : NeZero n := ⟨h⟩
  have p := size_pos (Fin n)
  simp only [fluct,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [show (Fintype.card (Fin n):ℝ) = size (Fin n) from rfl,mul_div_cancel₀ _ p.ne',
    ← singles,sub_self,mul_zero]

theorem shift_zero {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} (e : ∑ i, f i = 0) :
    blend (flat I) (shift f) = 0 := by
  have u (i j : I) : shift f i j = f i+f j-(if i=j then 2*f i else 0) := by
    by_cases t : i=j
    · subst i;rw [shift,ite_eq_left rfl,ite_eq_left rfl];ring
    rw [shift,ite_eq_right t,ite_eq_right t,sub_zero]
  rw [blend_flat]
  simp [u,sum_sub_distrib,sum_add_distrib,← mul_sum,e,nsmul_eq_mul]

theorem surplus_sq (u v : ℝ) :
    (surplus v)^2 ≤ (surplus u)^2 + 2*surplus u*(v-u)+(v-u)^2 := by
  have y : v-1 ≤ surplus u+(v-u) := by linarith [show u-1 ≤ surplus u from le_max_right _ _]
  by_cases t : v ≤ 1
  · rw [surplus,max_eq_left (by linarith : v-1 ≤ 0)]
    linarith only [sq_nonneg (surplus u+(v-u))]
  rw [surplus,max_eq_right (by linarith : 0 ≤ v-1)]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ v-1) y 2]

theorem risk_nn (bp : 0 ≤ B) (D : Data) (w : Fin n → ℝ) :
    0 ≤ risk D B w := mul_nonneg bp (sq_nonneg _)

theorem risk_small (bp : 1 ≤ B) (g : risk D B w ≤ 1) :
    surplus (ratioJ D w) ≤ 1 ∧ ratioJ D w ≤ 2 := by
  have j := (le_mul_of_one_le_left (sq_nonneg _) bp).trans g
  have t : surplus (ratioJ D w) ≤ 1 := by nlinarith
  exact ⟨t,by linarith [show ratioJ D w-1 ≤ surplus (ratioJ D w) from le_max_right _ _]⟩
