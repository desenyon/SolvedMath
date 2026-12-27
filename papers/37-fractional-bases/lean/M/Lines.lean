module
public import M.Lieb
public import M.Reserve

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus
open scoped ComplexConjugate

variable {D : Type} [Fintype D] {u v w : D → ℂ}

def dot (u v : D → ℂ) := ∑ d, conj (u d) * v d
def overlap (u v : D → ℂ) := ‖dot u v‖
theorem dot_rev (u v : D → ℂ) : dot v u = conj (dot u v) := by
  simp [dot, mul_comm]
theorem rev (u v : D → ℂ) : overlap u v = overlap v u := by
  rw [overlap,overlap,dot_rev v u,RCLike.norm_conj]
theorem nn (u v : D → ℂ) : 0 ≤ overlap u v := norm_nonneg _
theorem dot_norm (u : D → ℂ) : (dot u u).re = ∑ d, ‖u d‖^2 := by
  rw [dot,Complex.re_sum]
  exact sum_congr rfl fun _ _ => by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cs (u v : D → ℂ) : overlap u v ≤ √(dot u u).re * √(dot v v).re := by
  rw [dot_norm,dot_norm,overlap,dot]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul,RCLike.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem cap (hu : normalized u) (hv : normalized v) : overlap u v ≤ 1 := by
  have h := cs u v
  change dot u u = 1 at hu
  change dot v v = 1 at hv
  simpa [hu,hv] using h

theorem inner_sub (u v w : D → ℂ) : dot (u-v) w = dot u w - dot v w := by
  simp [dot, sub_mul,sum_sub_distrib]
theorem inner_add (u v w : D → ℂ) : dot (u+v) w = dot u w + dot v w := by
  simp [dot, add_mul,sum_add_distrib]
theorem inner_scale (a : ℂ) (u v : D → ℂ) : dot (a • u) v = conj a * dot u v := by
  simp [dot,mul_sum,mul_assoc]
theorem inner_scale_right (a : ℂ) (u v : D → ℂ) : dot u (a • v) = a * dot u v := by
  simp [dot,mul_sum,mul_left_comm]

theorem rotate {a : ℂ} (ha : ‖a‖ = 1) (hv : normalized v) : normalized (a • v) := by
  change dot (a • v) (a • v) = 1
  change dot v v = 1 at hv
  rw [inner_scale,inner_scale_right,hv,mul_one,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,ha]
  norm_num

theorem phase_exists (u v : D → ℂ) (h : 0 < overlap u v) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ dot u (a • v) = (overlap u v : ℂ) := by
  refine ⟨conj (dot u v) / (overlap u v : ℂ),?_,?_⟩
  · rw [norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact div_self h.ne'
  rw [inner_scale_right,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ((overlap u v ^ 2 : ℝ):ℂ) / _ = _
  rw [Complex.ofReal_pow,div_eq_iff (by exact_mod_cast h.ne'),sq]

theorem triangle (hu : normalized u) (hv : normalized v) (hw : normalized w) :
    overlap u w ≤ overlap v w + √(2-2*(dot u v).re) := by
  have e : (dot (u-v) (u-v)).re = 2-2*(dot u v).re := by
    change dot u u = 1 at hu
    change dot v v = 1 at hv
    rw [inner_sub,dot_rev (u-v) u,dot_rev (u-v) v,inner_sub,inner_sub,hu,hv,dot_rev u v]
    simp
    ring
  have h := cs (u-v) w
  change dot w w = 1 at hw
  rw [e,hw,Complex.one_re,sqrt_one,mul_one,overlap,inner_sub] at h
  unfold overlap
  linarith [norm_sub_norm_le (dot u w) (dot v w)]

theorem link (hu : normalized u) (hv : normalized v) (hw : normalized w)
    (h : level < overlap u v) : overlap u w ≤ overlap v w + 1/10^7 := by
  obtain ⟨a,ha,e⟩ := phase_exists u v (lt_trans (by norm_num [level]) h)
  have ht := triangle hu (rotate ha hv) hw
  rw [e,Complex.ofReal_re,show overlap (a • v) w = overlap v w by
    rw [overlap,inner_scale,norm_mul,RCLike.norm_conj,ha,one_mul];rfl] at ht
  exact ht.trans (add_le_add_right (sqrt_le_iff.mpr ⟨by norm_num,by unfold level at h; linarith⟩) _)

end Bases
