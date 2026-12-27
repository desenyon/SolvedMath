module
public import L.Interpolate
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Divided Filter Set Topology Layers

def biasZ (p b l : ℝ) := -(p*(1/16))*b^2*(1-l^2)
def stepZ (p b l : ℝ) := posZ (biasZ p b l) (b*l)
def legU (p b l : ℝ) := biasZ p b l * biasZ p b l - b^2*l^2*1*1
def legV (p b l : ℝ) := 1*biasZ p b l+biasZ p b l*1
def leg (p b l c h : ℝ) := entry (legU p b l) (legV p b l) (b*l) (b^2) c h
def multiplier (p b l : ℝ) :=
  posZ (1+(p*(1/16))*(p*(1/16))*b^2*(1-l^2)) (b*l*(-(p*(1/8))))
def packet (q d p b l : ℝ) :=
  let A := first d q (b^2) (Real.cos b) (Real.sinc b)
  let E := next d q (Real.cos b) (Real.sinc b)
  blend A E (ret d A) (ender d q E) (Real.sinc b) (stepZ p b l)
    (leg p b l 1 0) (leg p b l 0 1)

theorem step_sq (p b l : ℝ) :
    stepZ p b l ^ 2 = ↑(legU p b l)+I*↑(b*l:ℝ)*↑(legV p b l) := by
  unfold stepZ posZ legU legV
  push_cast
  linear_combination ((b:ℂ)*l)^2*I_sq

theorem step_add (p b l : ℝ) :
    stepZ p b l ^ 2 + ↑(b^2:ℝ) = ↑(b^2*(1-l^2):ℝ)*multiplier p b l := by
  rw [step_sq]
  unfold legU legV biasZ multiplier posZ
  push_cast
  ring

theorem to_bow (p b l : ℝ) : ↑(meridian p b) + stepZ p b l = bow p l b := by
  unfold stepZ posZ bow pitch biasZ
  simp only [posZ]
  push_cast
  ring

theorem leg_ct (p b c h l : ℝ) : ContinuousAt (fun y => leg p b y c h) l := by
  have hu : DifferentiableAt ℝ (legU p b) l := by unfold legU biasZ;fun_prop
  have hv : DifferentiableAt ℝ (legV p b) l := by unfold legV biasZ;fun_prop
  have hg : DifferentiableAt ℝ (fun y => (b*y)^2*legV p b y) l := by fun_prop
  have ht := (solve_rate (g:=fun y => (b*y)^2) c h hu.hasDerivAt hv.hasDerivAt
    (hasDerivAt_const l (b^2)) hg.hasDerivAt).continuousAt
  unfold leg entry rowZ
  fun_prop

theorem packet_ct (q d p b l : ℝ) : ContinuousAt (packet q d p b) l := by
  have h₁ := leg_ct p b 1 0 l
  have h₂ := leg_ct p b 0 1 l
  unfold packet blend line stepZ biasZ posZ
  fun_prop

variable {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
  (ha : 0 < meridian p b)

def ratioQ (p b : ℝ) := 1/meridian p b
def fog (p b : ℝ) := Real.exp (-meridian p b)
def leftWing (p b l : ℝ) := (1+↑(ratioQ p b)*stepZ p b l)*fabric p l b
def rightWing (p b l : ℝ) := multiplier p b l * packet (ratioQ p b) (fog p b) p b l

include hp hb ha
theorem wing_eq {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) : leftWing p b l = rightWing p b l := by
  have h := interpolation hb.1 (raw_rim hp hb ha rfl) (step_sq p b l)
  rw [raw_eq hp hb ha rfl,to_bow,fabric_eq hp hb,step_add,mul_left_comm,mul_assoc] at h
  have hh : (0:ℝ) < b^2*(1-l^2) := mul_pos (sq_pos_of_pos hb.1)
    (sub_pos.mpr (pow_lt_one₀ hl.1.le hl.2 (by decide)))
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hh.ne') h

theorem wings {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) : leftWing p b l = rightWing p b l := by
  have h₁ : ContinuousAt (leftWing p b) l := by
    have hf : ContinuousAt (fun q => fabric p q b) l :=
      shape_ct continuousAt_const continuousAt_const continuousAt_id
        continuousAt_const continuousAt_const
    unfold leftWing stepZ biasZ posZ
    fun_prop
  have h₂ : ContinuousAt (rightWing p b) l := by
    have h := packet_ct (ratioQ p b) (fog p b) p b l
    unfold rightWing multiplier posZ
    fun_prop
  have h : l ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one];exact hl
  have := mem_closure_iff_nhdsWithin_neBot.mp h
  refine tendsto_nhds_unique (h₁.continuousWithinAt (s:=Ioo 0 1)) ?_
  exact h₂.continuousWithinAt.congr' (eventually_mem_nhdsWithin.mono
    (fun _ hx => (wing_eq hp hb ha hx).symm))
end Lag.Wide
