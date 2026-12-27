module
public import L.HalfArc

@[expose] public section
noncomputable section
namespace Lag
open Complex Set Metric Filter Topology

def disc : Set ℂ := ball 0 (3/2)

theorem mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 3/2 := by
  simp [disc,mem_ball]

theorem ang_disc (x : ℝ) : ang x ∈ disc := by
  simp [mem_disc,ang,norm_exp]
  norm_num

theorem disc_real {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : (x:ℂ) ∈ disc := by
  rw [mem_disc,norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [h.1,h.2]

theorem disc_chart {z : ℂ} (h : z ∈ disc) (hz : z ≠ 0) : chart z ≠ 0 := by
  have hn := mem_disc.mp h
  have hi := abs_lt.mp ((abs_im_le_norm z).trans_lt hn)
  have hp : 2*(3/2:ℝ) < Real.pi := by
    have h0 := Real.pi_pos
    have h1 := Real.sin_lt (show 0 < Real.pi/6 by positivity)
    rw [Real.sin_pi_div_six] at h1
    linarith
  have a : (2*z).im = 2*z.im := by simp
  intro he
  have hg := sub_eq_zero.mp he
  have hl := Complex.log_exp (x:=2*z) (by rw [a];linarith [hi.1]) (by rw [a];linarith [hi.2])
  rw [hg,log_one] at hl
  exact hz ((mul_eq_zero.mp hl.symm).resolve_left two_ne_zero)

theorem disc_regular {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) : ArcRegular f := by
  exact hf.continuousOn.comp cont_ang.continuousOn (fun x _ => ang_disc x)

theorem trace_null {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc)
    (hr : ∀ x : ℝ, x ≠ 0 → x ∈ Icc (-1) 1 → (f x).im = 0) : traceArc f = 0 := by
  obtain ⟨G,hG⟩ := hf.isExactOn_ball
  rw [trace_primitive (G:=G) (disc_regular hf) (fun x _ => hG _ (ang_disc x))]
  let g := fun x : ℝ => (G x).im
  have hc : ContinuousOn g (Icc (-1) 1) :=
    fun x hx => (pull_im (x:=x) (hG _ (disc_real hx))).continuousAt.continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Icc (-1) 1) (h : x ≠ 0) : HasDerivAt g 0 x := by
    rw [←hr x h hx]
    exact pull_im (hG _ (disc_real hx))
  obtain ⟨_,_,hl⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) (by norm_num : (-1:ℝ) < 0)
    (hc.mono (Icc_subset_Icc_right zero_le_one))
    (fun x h => hd x ⟨h.1.le,h.2.le.trans zero_le_one⟩ h.2.ne)
  obtain ⟨_,_,hu⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) (by norm_num : (0:ℝ) < 1)
    (hc.mono (Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0)))
    (fun x h => hd x ⟨le_trans (by norm_num) h.1.le,h.2.le⟩ h.1.ne')
  norm_num [g] at hl hu
  rw [show (G (-1)).im = (G 1).im by linarith,sub_self,zero_div]
end Lag
