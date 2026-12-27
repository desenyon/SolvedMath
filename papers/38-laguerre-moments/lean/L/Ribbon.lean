module
public import L.Tube
public import L.Swing
public import L.CapTrace
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

def origin (s : ℝ) := √(2-s/2)
def light (s p : ℝ) (z : ℂ) := (1 + sliceD s p z).sqrt
def shadow (s p : ℝ) (z : ℂ) := (focus s z - p) / (light s p z + origin s)
def rayPoint (s : ℝ) (z h : ℂ) := (origin s:ℂ) + h*sinh z
def cover (s : ℝ) (z h : ℂ) := 2 - rayPoint s z h ^ 2
def coord (s : ℝ) (z h : ℂ) := focus s z - h * (2*(origin s:ℂ) + h*sinh z)
def ribbon (n : ℕ) (s : ℝ) (z h : ℂ) := 2 * coord s z h ^ n / (cover s z h).sqrt

variable {s p : ℝ} (hs : s ∈ Ioo 0 4) {z : ℂ}

theorem light_re (s p : ℝ) (z : ℂ) : 0 ≤ (light s p z).re := by
  rw [light,Cert.sqrt_re];positivity

theorem light_sq (s p : ℝ) (z : ℂ) : light s p z ^ 2 = 1 + sliceD s p z :=
  Cert.sqrt_square _

include hs

theorem origin_pos : 0 < origin s := Real.sqrt_pos.mpr (by linarith [hs.2])
theorem origin_sq : (origin s)^2 = 2-s/2 := Real.sq_sqrt (by linarith [hs.2])
theorem light_sum (p : ℝ) (z : ℂ) : light s p z + (origin s:ℂ) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [add_re,ofReal_re,zero_re] at hh
  linarith [light_re s p z,origin_pos hs]

theorem shadow_mul (p : ℝ) (hz : z.im ∈ Ico 0 Real.pi) :
    shadow s p z * sinh z = light s p z - origin s := by
  rw [shadow,div_mul_eq_mul_div,focus_eq s p hz,div_eq_iff (light_sum hs p z),
    mul_comm (light s p z - _),←sq_sub_sq,light_sq,←ofReal_pow,origin_sq hs]
  push_cast
  ring

theorem ray_shadow (p : ℝ) (hz : z.im ∈ Ico 0 Real.pi) :
    rayPoint s z (shadow s p z) = light s p z := by
  rw [rayPoint,shadow_mul hs p hz]
  ring

theorem cover_shadow (p : ℝ) (hz : z.im ∈ Ico 0 Real.pi) :
    cover s z (shadow s p z) = 1 - sliceD s p z := by
  rw [cover,ray_shadow hs p hz,light_sq]
  ring

theorem coord_shadow (p : ℝ) (hz : z.im ∈ Ico 0 Real.pi) :
    coord s z (shadow s p z) = p := by
  rw [coord,shadow_mul hs p hz,
    show 2*(origin s:ℂ)+(light s p z-origin s) = light s p z + origin s by ring,
    shadow,div_mul_cancel₀ _ (light_sum hs p z)]
  ring

theorem ray_slit {u : ℂ} (hu : (u^2).re < 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    2 - ((origin s:ℂ) + t*(u - origin s))^2 ∈ slitPlane := by
  let w := (origin s:ℂ) + t*(u-origin s)
  have hr : w.re = (1-t)*origin s+t*u.re := by simp [w];ring
  have hi : w.im = t*u.im := by simp [w]
  change 2-w^2 ∈ slitPlane
  rw [mem_slitPlane_iff]
  rw [sq,mul_re] at hu
  simp only [sq,sub_re,sub_im,mul_re,mul_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  by_cases h : w.re=0
  · left;rw [h];nlinarith [sq_nonneg w.im]
  by_cases k : w.im=0
  · left
    rw [k,hr];simp only [mul_zero,sub_zero]
    have hv : t*(u.re*u.re) ≤ 2*t := by
      rw [hi] at k
      rcases mul_eq_zero.mp k with hh|hh
      · simp [hh]
      · rw [hh,zero_mul,sub_zero] at hu
        rw [mul_comm (2:ℝ) t]
        exact mul_le_mul_of_nonneg_left hu.le ht.1
    rcases ht.2.eq_or_lt with he|he
    · rw [hi,he,one_mul] at k
      rw [he]
      simpa [k] using sub_pos.mpr hu
    have h₁ := mul_pos (sub_pos.mpr he) hs.1
    have h₂ := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (u.re-origin s))
    nlinarith [congrArg (fun r => (1-t)*r) (origin_sq hs)]
  right
  rw [mul_comm w.im,←two_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (mul_ne_zero h k))

theorem cover_slit (hz : z.im ∈ Ico 0 Real.pi) (hp : 0 < (1 - sliceD s p z).re)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    cover s z (t*shadow s p z) ∈ slitPlane := by
  rw [cover,rayPoint,mul_assoc,shadow_mul hs p hz]
  apply ray_slit hs _ ht
  rw [light_sq,add_re,one_re]
  rw [sub_re,one_re] at hp
  linarith
end Lag
