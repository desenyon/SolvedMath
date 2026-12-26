module
public import K.Spike
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {m n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

theorem full (h : Hered H) : 0 ≤ gamma (coeff H) := by
  have e : compMap H 1 1 = H := by
    apply LinearMap.ext
    intro X
    simp [compMap,sand]
  simpa only [e] using h n 1 1

theorem spike_zero (u v : Fin n → ℂ) (h : u = 0 ∨ v = 0) :
    spike u v = 0 := by
  apply LinearMap.ext
  intro X
  rcases h with rfl|rfl <;> simp [spike,sand]

theorem gm_spike (h : Hered H) (u v : Fin n → ℂ) {t : ℂ} (ht : 0 ≤ t) :
    0 ≤ gamma (coeff (H + t • spike u v)) := by
  cases n with
  | zero => rw [gamma_zero]; norm_num
  | succ n =>
    by_cases hz : u = 0 ∨ v = 0
    · rw [spike_zero _ _ hz, smul_zero,add_zero]; exact full h
    obtain ⟨U,hU,eu⟩ := align u (not_or.mp hz).1
    obtain ⟨V,hV,ev⟩ := align v (not_or.mp hz).2
    have hg : 0 ≤ gamma (coeff (compMap (H + t • spike u v) U V)) := by
      rw [comp_add,comp_scale,spike_comp,eu,ev,gm_point]
      exact add_nonneg (h _ _ _) (mul_nonneg ht (hereditary h U V _ _ _))
    rw [gm_comp,←mul_assoc] at hg
    let d := U.det * star U.det * (star V.det * V.det)
    have hd : 0 < d := mul_pos (mul_star_self_pos_iff.mpr hU) (star_mul_self_pos_iff.mpr hV)
    simpa only [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] using
      mul_nonneg (inv_nonneg.mpr hd.le) (show 0 ≤ d * _ from hg)

theorem add_spike (h : Hered H) (u v : Fin n → ℂ) {t : ℂ} (ht : 0 ≤ t) :
    Hered (H + t • spike u v) := by
  intro m U V
  rw [comp_add,comp_scale,spike_comp]
  exact gm_spike (hereditary h _ _) _ _ ht

theorem gm_scale (t : ℂ) (G : Sq n →ₗ[ℂ] Sq n) :
    gamma (coeff (t • G)) = t^n * gamma (coeff G) := by
  simp only [gamma,coeff,LinearMap.smul_apply,Matrix.smul_apply,smul_eq_mul,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem scale_good (h : Hered H) {t : ℂ} (ht : 0 ≤ t) : Hered (t • H) := by
  intro m U V
  rw [comp_scale,gm_scale]
  exact mul_nonneg (pow_nonneg ht _) (h _ _ _)

end Slice
