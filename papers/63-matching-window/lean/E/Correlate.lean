module
public import E.Local

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

theorem real_jump (v : I → G) (u : G) :
    ∑ χ : CharF G, amp v χ * (χ u).re =
      size G * ∑ z, hist v z * hist v (z+u) := by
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
  have e (χ : CharF G) : ‖wave χ g‖^2 = 2 * (amp v χ - amp v χ * (χ u).re) := by
    rw [shift,wave_hist,norm_mul,mul_pow,amp,χ.map_neg_eq_inv,χ.inv_apply_eq_conj]
    have a := Complex.sq_norm (χ u)
    rw [χ.norm_apply,Complex.normSq_apply] at a
    rw [Complex.sq_norm (1 - _),Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.conj_re,Complex.conj_im]
    linear_combination -‖∑ i, χ (v i)‖^2 * a
  have f : ∑ z, (hist v (z+u))^2 = hits v :=
    (Equiv.sum_comp (Equiv.addRight u) (fun z => (hist v z)^2)).trans (hist_sum v)
  have t := spectral g
  simp only [e,← mul_sum,sum_sub_distrib,amp_sum] at t
  simp only [g,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,hist_sum,f] at t
  linarith only [t]

theorem cost_cos [Nonempty I] (v : I → G) (S : Finset I) (p : G → I)
    (hp : ∀ i ∈ S, ∀ a b, v b = v a + v i → p (v a) = i ∨ p (v b) = i)
    {r : ℝ} (hr : 0 < r) (hs : r^2 = S.card) :
    avg (fourier G) (fun χ => power (flat I) v χ * ∑ i ∈ S, (χ (v i)).re) ≤
      2*r*coll (flat I) v := by
  simp only [fourier_sum,flat_power,flat_coll,div_mul_eq_mul_div,← sum_div,mul_sum]
  rw [sum_comm]
  simp only [real_jump,← mul_sum]
  have h := neighbor_energy v S p hp hr hs
  have a := size_pos G
  have b := size_pos I
  field_simp
  exact h
