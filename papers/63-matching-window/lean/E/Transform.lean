module
public import E.Mix

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical ComplexConjugate
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def wave (χ : CharF G) (h : G → ℝ) := ∑ a, (h a : ℂ) * χ a

theorem orth (a : G) : ∑ χ : CharF G, (χ a).re = size G * ind (a=0) := by
  rw [← Complex.re_sum, AddChar.sum_apply_eq_ite]
  by_cases e : a=0 <;> simp [e,size]

theorem spectral (h : G → ℝ) :
    ∑ χ : CharF G, ‖wave χ h‖^2 = size G * ∑ a, (h a)^2 := by
  have e (χ : CharF G) : ‖wave χ h‖^2 =
      ∑ a, ∑ b, h a * h b * (χ (a-b)).re := by
    have w : wave χ h * conj (wave χ h) =
        ∑ a, ∑ b, ((h a * h b : ℝ) : ℂ) * χ (a-b) := by
      unfold wave
      rw [map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_inv,χ.inv_apply_eq_conj]
      simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at w
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] using congrArg Complex.re w
  simp only [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [← mul_sum,orth,sub_eq_zero]
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · rw [yes rfl];ring
  intro b _ ne
  rw [no ne.symm,mul_zero,mul_zero]

def amp (v : I → G) (χ : CharF G) : ℝ := ‖∑ i, χ (v i)‖^2
def hist (v : I → G) (z : G) := ∑ i, ind (v i = z)
def hits (v : I → G) := ∑ i, ∑ j, ind (v i = v j)

omit [AddCommGroup G] in
theorem hist_sum (v : I → G) : ∑ z, (hist v z)^2 = hits v := by
  simp only [hist,pow_two,Finset.sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (v j) (mem_univ _)]
  · rw [yes (show v j = v j from rfl),one_mul]
  intro z _ ne
  rw [no ne.symm,zero_mul]

theorem wave_hist (v : I → G) (χ : CharF G) : wave χ (hist v) = ∑ i, χ (v i) := by
  simp only [wave,hist,Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (v i) (mem_univ _)]
  · simp
  intro z _ ne
  simp [ne.symm]

theorem amp_sum (v : I → G) : ∑ χ : CharF G, amp v χ = size G * hits v := by
  simpa only [wave_hist,hist_sum,amp] using spectral (hist v)

def jump (v : I → G) (u : G) := ∑ z, (hist v z - hist v (z+u))^2

theorem jump_le (v : I → G) (u : G) :
    size G * jump v u ≤ 4 * ∑ χ : CharF G, amp v χ * ind (χ u ≠ 1) := by
  let g (z : G) := hist v z - hist v (z+u)
  have shift (χ : CharF G) : wave χ g = wave χ (hist v) * (1 - χ (-u)) := by
    rw [mul_sub,mul_one]
    simp only [wave,g,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    congr 1
    rw [Finset.sum_mul]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight u)]
    apply sum_congr rfl
    intro a _
    simp [mul_assoc,← AddChar.map_add_eq_mul]
  rw [jump,← spectral g,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [shift,wave_hist,norm_mul,mul_pow,amp]
  by_cases h : χ u = 1
  · rw [χ.map_neg_eq_inv,h,inv_one,sub_self,norm_zero]
    simp
  rw [yes h,mul_one,mul_comm (4:ℝ)]
  have w := norm_sub_le (1:ℂ) (χ (-u))
  rw [norm_one,χ.norm_apply] at w
  exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ((1:ℂ)-χ (-u))]) (sq_nonneg _)
