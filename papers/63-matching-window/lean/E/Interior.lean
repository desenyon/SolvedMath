module
public import E.Stock

@[expose] public section
noncomputable section
namespace Expo.Data.Interior
open Finset Real
open scoped Classical
variable {D : Data} {I : Type} [Fintype I] {w : I → ℝ}

theorem layer (h : Interior D w) (r : Ready D) :
    Layer (D.l*size I) D.l w (h.bias r) (1/(D.l*size I)^2) D.u := by
  refine ⟨r.lp,h.lower,?_,by linarith [h.room.lower r],rfl,rfl,?_⟩
  · intro i
    exact mul_div_cancel₀ _ (h.total_pos r).ne'
  rw [u,← exp_log r.Np,← exp_sub,exp_le_exp]
  have m := h.heavy
  rw [massFee,total] at m
  have z : 1/(D.l*size I) ≤ 1 := (div_le_self zero_le_one (by linarith [h.room.lower r]))
  linarith only [m,r.eq,r.form,z]

theorem leverage (h : Interior D w) (r : Ready D) {s : ℝ} (sp : 0 < s) :
    2*(1000/D.root (size I) s)^4 * mom w 4 ≤ s := by
  have np := h.room.np r
  have q := h.light
  have rp := r.Rp
  have dp := r.Np
  rw [thinFee,scale,thin] at q
  rw [div_pow,root_pow r np sp,ratio]
  field_simp at q ⊢
  have z : 0 ≤ mom w 4 := mom_nn _ 2
  apply le_of_mul_le_mul_left _ np
  linarith only [q,mul_nonneg dp.le (sq_nonneg (mom w 2)),
    mul_nonneg (mul_nonneg dp.le np.le) z]

theorem biased (h : Interior D w) (r : Ready D) :
    avg (h.bias r) w = sqWt w/total w := by
  simp only [avg,bias,sqWt,div_mul_eq_mul_div,← sum_div,pow_two]

theorem average (h : Interior D w) (r : Ready D) :
    avg (h.bias r) w ≤ 2*D.N*D.l := by
  rw [h.biased r,div_le_iff₀ (h.total_pos r)]
  linarith only [h.square_le r,mul_le_mul_of_nonneg_left (h.half r)
    (mul_pos r.Np r.lp).le]

theorem diagonal (h : Interior D w) (r : Ready D) :
    avg (h.bias r) (h.bias r).wt ≤ 4*D.l := by
  have q : avg (h.bias r) (h.bias r).wt = avg (h.bias r) w / total w := by
    simp only [avg,bias,← mul_div_assoc,← sum_div]
  rw [q,div_le_iff₀ (h.total_pos r)]
  linarith only [h.average r,mul_le_mul_of_nonneg_left (h.half r) r.lp.le]
