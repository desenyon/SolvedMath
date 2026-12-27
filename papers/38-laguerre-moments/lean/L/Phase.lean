module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import L.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section
namespace Lag
open Real Set Filter Topology
structure Turn (c a : ℝ) : Prop where
  coeff : 0 < c
  pos : 0 < a
  small : a < π/2
  root : a * tan a = c

theorem turn_exists {c : ℝ} (hc : 0 < c) : ∃ a, Turn c a := by
  obtain ⟨b,hb,hl,hg⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ b in 𝓝[<] (π/2), b ∈ Iio (π/2)).and
    (((lt_mem_nhds (show π/4 < π/2 by linarith [pi_pos])).filter_mono nhdsWithin_le_nhds).and
    (tendsto_tan_pi_div_two.eventually (eventually_ge_atTop (c/(π/4)))))).exists
  have hp : 0 < π/4 := by positivity
  have hl' : 0 < b := hp.trans hl
  have hu : c ≤ b*tan b := by
    have ht : c ≤ tan b*(π/4) := (div_le_iff₀ hp).mp hg
    exact ht.trans (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left hl.le ((div_pos hc hp).le.trans hg))
  have hcont : ContinuousOn (fun t => t * tan t) (Icc 0 b) :=
    continuousOn_id.mul (continuousOn_tan.mono fun t ht =>
      (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt hb⟩).ne')
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hl'.le hcont
    (show c ∈ Icc ((0:ℝ)*tan 0) (b*tan b) from ⟨by simpa using hc.le,hu⟩)
  refine ⟨a,hc,?_,ha.2.trans_lt hb,he⟩
  exact lt_of_le_of_ne ha.1 (fun h => by simp only [←h,zero_mul] at he;exact hc.ne he)

def reach (c u : ℝ) := √(u * tan u / c)
def height (c u : ℝ) := √(cos u / (c * sinc u))

namespace Turn
variable {c a u : ℝ} (t : Turn c a)
include t
theorem cosine (hu : u ∈ Icc 0 a) : 0 < cos u :=
  cos_pos_of_mem_Ioo ⟨by linarith [hu.1,pi_pos],hu.2.trans_lt t.small⟩

theorem sinc_pos (hu : u ∈ Icc 0 a) : 0 < sinc u := by
  rcases hu.1.eq_or_lt with h|h
  · rw [←h,sinc_zero]; norm_num
  rw [sinc_of_ne_zero h.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi h (by linarith [hu.2,t.small,pi_pos])) h

theorem height_pos (hu : u ∈ Icc 0 a) : 0 < height c u :=
  sqrt_pos.mpr (div_pos (t.cosine hu) (mul_pos t.coeff (t.sinc_pos hu)))

theorem reach_ct : ContinuousOn (reach c) (Icc 0 a) :=
  ((continuousOn_id.mul (continuousOn_tan.mono fun _ ht => (t.cosine ht).ne')).div_const c).sqrt

theorem height_ct : ContinuousOn (height c) (Icc 0 a) :=
  (continuous_cos.continuousOn.div (continuous_const.mul continuous_sinc).continuousOn
    (fun _ hu => (mul_pos t.coeff (t.sinc_pos hu)).ne')).sqrt

theorem reach_end : reach c a = 1 := by
  rw [reach,t.root,div_self t.coeff.ne',sqrt_one]

theorem reach_mem (hu : u ∈ Ioo 0 a) : reach c u ∈ Ioo 0 1 := by
  have h := tan_pos_of_pos_of_lt_pi_div_two hu.1 (hu.2.trans t.small)
  have h' := strictMonoOn_tan
    (show u ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,hu.1],hu.2.trans t.small⟩)
    ⟨by linarith [pi_pos,t.pos],t.small⟩ hu.2
  have z := div_pos (mul_pos hu.1 h) t.coeff
  have e : u*tan u/c < 1 := (div_lt_one t.coeff).mpr (by
    rw [←t.root]; exact mul_lt_mul hu.2 h'.le h t.pos.le)
  exact ⟨sqrt_pos.mpr z,by simpa [reach] using Real.sqrt_lt_sqrt z.le e⟩

theorem reach_deriv (hu : u ∈ Ioo 0 a) :
    ∃ v, 0 < v ∧ HasDerivAt (reach c) v u := by
  have hp := (t.cosine (Ioo_subset_Icc_self hu)).ne'
  have h := tan_pos_of_pos_of_lt_pi_div_two hu.1 (hu.2.trans t.small)
  have z := div_pos (mul_pos hu.1 h) t.coeff
  refine ⟨_,?_,(((hasDerivAt_id' u).mul (hasDerivAt_tan hp)).div_const c).sqrt z.ne'⟩
  exact div_pos (div_pos (add_pos_of_pos_of_nonneg (mul_pos one_pos h)
    (mul_nonneg hu.1.le (by positivity))) t.coeff) (mul_pos (by norm_num) (sqrt_pos.mpr z))

theorem height_sq (hu : u ∈ Ioo 0 a) :
    height c u ^ 2 = u / (c * tan u) := by
  have hc := t.cosine (Ioo_subset_Icc_self hu)
  rw [height,sq_sqrt (div_pos hc (mul_pos t.coeff (t.sinc_pos (Ioo_subset_Icc_self hu)))).le,
    sinc_of_ne_zero hu.1.ne',tan_eq_sin_div_cos]
  have hs := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2,t.small,pi_pos])
  have := t.coeff
  have := hu.1
  field_simp
theorem shape (hu : u ∈ Ioo 0 a) :
    height c u * reach c u * c = u ∧ reach c u = height c u * tan u := by
  have h := tan_pos_of_pos_of_lt_pi_div_two hu.1 (hu.2.trans t.small)
  have z := div_pos (mul_pos hu.1 h) t.coeff
  have hs : reach c u ^ 2 = u * tan u/c := sq_sqrt z.le
  have hh := t.height_sq hu
  have hp := t.height_pos (Ioo_subset_Icc_self hu)
  have he := (t.reach_mem hu).1
  have hc := t.coeff
  constructor
  · have hv : (height c u * reach c u * c)^2 = u^2 := by
      rw [mul_pow,mul_pow,hh,hs]
      field_simp
    nlinarith only [hv,mul_pos (mul_pos hp he) hc,hu.1]
  · have hv : reach c u ^ 2 = (height c u * tan u)^2 := by
      rw [mul_pow,hh,hs]
      field_simp
    nlinarith only [hv,mul_pos hp h,he]

theorem height_deriv (hu : u ∈ Ioo 0 a) :
    ∃ v, HasDerivAt (height c) v u := by
  obtain ⟨v,_,hv⟩ := t.reach_deriv hu
  have hn := mul_pos (t.reach_mem hu).1 t.coeff
  refine ⟨_,((hasDerivAt_id' u).div (hv.mul_const c) hn.ne').congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
  exact (eq_div_iff (mul_pos (t.reach_mem hw).1 t.coeff).ne').mpr
    (by rw [←mul_assoc];exact (t.shape hw).1)
end Turn
end Lag
