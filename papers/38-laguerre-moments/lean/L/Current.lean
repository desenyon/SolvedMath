module
public import L.Rotate
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex

def drive (m l b : ℝ) := 1 - ↑(b*l*m)*I
def flow (J Z : ℝ → ℂ) (b : ℝ) := (J b / (Z b).sqrt).re
def change (j z dj dz : ℂ) (b : ℝ) := (dj*z-j*dz/2)/b
def realRate (t m B U E : ℝ) := t*m*B-(U+t*m*E)/2
def imagRate (x m A U E : ℝ) := -m*A-(E-x*m*U)/2

variable {z dz : ℂ} {b l m A B U E : ℝ}

theorem drive_deriv (b l m : ℝ) :
    HasDerivAt (drive m l) (-(↑(l*m)*I)) b := by
  simpa only [one_mul] using! (((((hasDerivAt_id' b).mul_const l).mul_const m).ofReal_comp.mul_const I).const_sub 1)

theorem current_re (hb : 0 < b) (hz : z.im = b*l*B) (hu : dz.re = b*U)
    (he : dz.im = l*E) (m : ℝ) :
    (change (drive m l b) z (-(↑(l*m)*I)) dz b).re = realRate (l^2) m B U E := by
  rw [change,div_ofReal_re,div_eq_iff hb.ne',drive,realRate]
  simp only [sub_re,mul_re,mul_im,div_re,neg_re,neg_im,sub_im,I_re,I_im,ofReal_re,
    ofReal_im,one_re,one_im,hz,hu,he,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),normSq_apply]
  ring

theorem current_im (hb : 0 < b) (ha : z.re = A) (hz : z.im = b*l*B) (hu : dz.re = b*U)
    (he : dz.im = l*E) (m : ℝ) :
    z.im * (change (drive m l b) z (-(↑(l*m)*I)) dz b).im =
      l^2*B*imagRate (b^2) m A U E := by
  rw [change,div_ofReal_im,←mul_div_assoc,div_eq_iff hb.ne',drive,imagRate]
  simp only [sub_re,mul_re,mul_im,div_im,neg_re,neg_im,sub_im,I_re,I_im,ofReal_re,
    ofReal_im,one_re,one_im,ha,hz,hu,he,(show (2:ℂ).re = 2 by norm_num),(show (2:ℂ).im = 0 by norm_num),normSq_apply]
  ring

theorem sqrt_chain {Z : ℝ → ℂ} (hd : HasDerivAt Z dz b) (hz : 0 < (Z b).re) :
    HasDerivAt (fun t => (Z t).sqrt) (dz/(2*(Z b).sqrt)) b := by
  have h := (Complex.hasDerivAt_sqrt (mem_slitPlane_iff.mpr (Or.inl hz))).scomp b hd
  rw [smul_eq_mul,show (-1/2:ℂ) = -2⁻¹ by ring,cpow_neg,
    ←show (Z b).sqrt = (Z b)^(2⁻¹ : ℂ) by rfl] at h
  rw [show dz*((Z b).sqrt⁻¹ / 2) = dz/(2*(Z b).sqrt) by ring] at h
  exact h

theorem flow_deriv {J Z : ℝ → ℂ} {dj : ℂ} (hb : 0 < b) (hj : HasDerivAt J dj b)
    (hd : HasDerivAt Z dz b) (hz : 0 < (Z b).re) :
    HasDerivAt (flow J Z)
      (b*(change (J b) (Z b) dj dz b / (Z b*(Z b).sqrt)).re) b := by
  have hs := sqrt_nonzero hz
  have h := reCLM.hasFDerivAt.comp_hasDerivAt b (hj.div (sqrt_chain hd hz) hs)
  have hn : Z b ≠ 0 := fun he => hz.ne' (by rw [he,zero_re])
  have hn' := ofReal_ne_zero.mpr hb.ne'
  have he : (↑b:ℂ)*(change (J b) (Z b) dj dz b / (Z b*(Z b).sqrt)) =
      (dj*(Z b).sqrt-J b*(dz/(2*(Z b).sqrt)))/(Z b).sqrt^2 := by
    rw [change,sqrt_square]
    field_simp
    rw [sqrt_square];ring
  have e := congrArg re he
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at e
  rw [e]
  exact h

end Lag.Cert
