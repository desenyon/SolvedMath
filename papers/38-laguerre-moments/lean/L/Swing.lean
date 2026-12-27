module
public import L.Partner
public import L.Profile
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
namespace Lag.Cert
open Set Real MeasureTheory

def allowance (v l : ℝ) := v + (5/2)*l^2*(1-l^2)
def reading (Z : ℝ → ℝ → ℂ) (m b x : ℝ) := gain (Z (sin x)) m (sin x) b
def swing (Z : ℝ → ℝ → ℂ) (m b : ℝ) :=
  ∫ x in (0:ℝ)..π/2, reading Z m b x

structure Balance (Z : ℝ → ℝ → ℂ) (m : ℝ) : Prop where
  bound : |m| ≤ 1/8
  ct : ∀ b ∈ Ioo 0 π, ContinuousOn (reading Z m b) (Icc 0 (π/2))
  test : ∀ b ∈ Ioo 0 π, ∃ v, ∀ l ∈ Icc (0:ℝ) 1, Check (Z l) m l b (allowance v l)

theorem reflect_angle {x : ℝ} (h : x ∈ Icc 0 (π/2)) : π/2-x ∈ Icc 0 (π/2) := by
  constructor <;> linarith [h.1,h.2]

theorem sine_mem {x : ℝ} (h : x ∈ Icc 0 (π/2)) : sin x ∈ Icc (0:ℝ) 1 :=
  ⟨sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos]),sin_le_one x⟩

namespace Balance
variable {Z : ℝ → ℝ → ℂ} {m : ℝ} (h : Balance Z m)
include h

theorem nonneg {b : ℝ} (hb : b ∈ Ioo 0 π) : 0 ≤ swing Z m b := by
  refine intervalIntegral.integral_nonneg (by positivity) ?_
  intro x hx
  obtain ⟨v,hv⟩ := h.test b hb
  apply le_of_lt
  apply gain_pos _ (hv _ (sine_mem hx)).1
  rw [abs_mul,abs_mul,abs_of_pos hb.1]
  have h₁ := mul_le_of_le_one_right hb.1.le (abs_sin_le_one x)
  exact (mul_le_mul (h₁.trans (hb.2.trans pi_lt_four).le) h.bound
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem pair {x : ℝ} (hx : x ∈ Icc 0 (π/2)) :
    MonotoneOn (fun b => reading Z m b x + reading Z m b (π/2-x)) (Ioo 0 π) := by
  have he : sin x ^ 2 + sin (π/2-x)^2=1 := by rw [sin_pi_div_two_sub,sin_sq_add_cos_sq]
  choose v hv using h.test
  let w := fun b => if hb : b ∈ Ioo 0 π then allowance (v b hb) (sin x) else 0
  refine paired (v:=w) he ?_ ?_
  · intro b hb
    simpa only [w,dite_eq_left hb] using hv b hb _ (sine_mem hx)
  intro b hb
  have e : w b = allowance (v b hb) (sin (π/2-x)) := by
    simp only [w,dite_eq_left hb,allowance]
    rw [show 1-sin x^2 = sin (π/2-x)^2 by linarith,show 1-sin (π/2-x)^2=sin x^2 by linarith]
    ring
  rw [e]
  exact hv b hb _ (sine_mem (reflect_angle hx))

def total (Z : ℝ → ℝ → ℂ) (m b x : ℝ) :=
  reading Z m b x + reading Z m b (π/2-x)

theorem total_ct {b : ℝ} (hb : b ∈ Ioo 0 π) :
    ContinuousOn (total Z m b) (Icc 0 (π/2)) :=
  (h.ct b hb).add ((h.ct b hb).comp (continuousOn_const.sub (continuousOn_id' _)) (fun _ => reflect_angle))

theorem total_integral {b : ℝ} (hb : b ∈ Ioo 0 π) :
    (∫ x in (0:ℝ)..π/2, total Z m b x) = swing Z m b + swing Z m b := by
  have hi := h.ct b hb
  have hj : ContinuousOn (fun x => reading Z m b (π/2-x)) (Icc 0 (π/2)) :=
    hi.comp (continuousOn_const.sub (continuousOn_id' _)) (fun _ => reflect_angle)
  rw [←uIcc_of_le (show (0:ℝ) ≤ π/2 by positivity)] at hi hj
  unfold total swing
  rw [intervalIntegral.integral_add hi.intervalIntegrable hj.intervalIntegrable,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

theorem inc : MonotoneOn (swing Z m) (Ioo 0 π) := by
  intro b hb c hc he
  have hi := h.total_ct hb
  have hj := h.total_ct hc
  have hn : (0:ℝ) ≤ π/2 := by positivity
  rw [←uIcc_of_le hn] at hi hj
  have hh := intervalIntegral.integral_mono_on hn (μ:=volume)
    hi.intervalIntegrable hj.intervalIntegrable (fun x hx => h.pair hx hb hc he)
  rw [h.total_integral hb,h.total_integral hc] at hh
  linarith
end Balance

def rate (Z : ℝ → ℝ → ℝ → ℂ) (s p : ℝ) := swing (Z p) (p/8) (theta s p)/π^2

theorem to_profile {Z : ℝ → ℝ → ℝ → ℂ}
    (h : ∀ p ∈ Ioo (-1) 1, Balance (Z p) (p/8))
    (hc : ∀ s ∈ Ioo (0:ℝ) 4, ContinuousOn (rate Z s) (coreAt s))
    (he : ∀ (n : ℕ) s, s ∈ Ioo (0:ℝ) 4 →
      ∃ H : ℝ → ℝ, ContinuousOn H (spanAt s) ∧
        (∀ p ∈ coreAt s, HasDerivAt H (-(p^n * rate Z s p)) p) ∧
        H (-boundary s) - H (boundary s) = cutTrace n s) :
    Profile (rate Z) := by
  refine ⟨hc,?_,?_,he⟩
  · intro s hs p hp
    have hm := boundary_subset hs (core_sub _ hp)
    exact div_nonneg ((h p hm).nonneg (theta_mem hs hp)) (sq_nonneg _)
  intro s hs t ht hst p hp
  have ht' := core_sub _ hp
  have hs' := core_nested hs ht hst ht'
  have hm := boundary_subset ht ht'
  have hh : theta t p ≤ theta s p := by
    by_contra! hn
    have ha := altitude_dec hm (theta_spec hs (core_sub _ hs')).1 (theta_spec ht ht').1 hn
    rw [(theta_spec hs (core_sub _ hs')).2,(theta_spec ht ht').2] at ha
    exact hst.not_ge ha.le
  exact div_le_div_of_nonneg_right ((h p hm).inc (theta_mem ht hp) (theta_mem hs hs') hh)
    (sq_nonneg _)
end Lag.Cert
