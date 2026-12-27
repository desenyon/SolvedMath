module
public import L.Apex
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

def arch (e c d : ℂ) (x : ℝ) :=
  e + c * ↑(Real.sin x - 1 : ℝ) + d * ↑(Real.sin x ^ 2 - 1 : ℝ)
def travel (c d : ℂ) (x : ℝ) :=
  c * ↑(Real.cos x) + d * ↑(2 * Real.sin x * Real.cos x)

def pitch (p b : ℝ) : ℝ := p*b^2/16
def pitchD (p b v : ℝ) : ℝ := (b^2 + p*(2*b*v))/16
def bow (p l b : ℝ) := posZ (meridian p b + pitch p b * (l^2-1)) (b*l)
def wire (s p : ℝ) := arch (endpoint s p) (↑(theta s p)*I) (pitch p (theta s p))
def speed (s p : ℝ) := travel (↑(theta s p)*I) (pitch p (theta s p))
def paramSpeed (s p : ℝ) := arch (rootRate s p) (↑(rootRate s p).im*I)
  (pitchD p (theta s p) (rootRate s p).im)
def crossed (s p : ℝ) := travel (↑(rootRate s p).im*I)
  (pitchD p (theta s p) (rootRate s p).im)

@[simp] theorem arch_top (e c d : ℂ) : arch e c d (Real.pi/2) = e := by simp [arch]
@[simp] theorem wire_top (s p : ℝ) : wire s p (Real.pi/2) = endpoint s p :=
  arch_top _ _ _
@[simp] theorem paramSpeed_top (s p : ℝ) : paramSpeed s p (Real.pi/2) = rootRate s p :=
  arch_top _ _ _

theorem wire_bow (s p x : ℝ) :
    wire s p x = bow p (Real.sin x) (theta s p) := by
  unfold wire arch bow endpoint rim posZ
  push_cast;ring

theorem speed_drive (s p x : ℝ) : speed s p x =
    ↑(theta s p * Real.cos x) * I * Cert.drive (p/8) (Real.sin x) (theta s p) := by
  unfold speed travel pitch Cert.drive
  push_cast;ring_nf;rw [I_sq];ring

theorem arch_deriv (e c d : ℂ) (x : ℝ) :
    HasDerivAt (arch e c d) (travel c d x) x := by
  have h := Real.hasDerivAt_sin x
  have hh : HasDerivAt (fun u => Real.sin u ^ 2 - 1) (2*Real.sin x*Real.cos x) x := by
    simpa using! (h.pow 2).sub_const 1
  exact (((h.sub_const 1).ofReal_comp.const_mul c).const_add e).add (hh.ofReal_comp.const_mul d)

theorem wire_x (s p x : ℝ) : HasDerivAt (wire s p) (speed s p x) x := arch_deriv _ _ _ _
theorem paramSpeed_x (s p x : ℝ) : HasDerivAt (paramSpeed s p) (crossed s p x) x :=
  arch_deriv _ _ _ _

variable {s p : ℝ} (hs : s ∈ Ioo 0 4)
include hs

theorem wire_p (hp : p ∈ coreAt s) (x : ℝ) :
    HasDerivAt (fun q => wire s q x) (paramSpeed s p x) p ∧
    HasDerivAt (fun q => speed s q x) (crossed s p x) p := by
  have he := endpoint_deriv hs hp
  have ht : HasDerivAt (theta s) (rootRate s p).im p := by
    have h := imCLM.hasFDerivAt.comp_hasDerivAt p he
    simpa only [Function.comp_def,imCLM_apply,endpoint_im] using! h
  have hc := ht.ofReal_comp.mul_const I
  have hd : HasDerivAt (fun q => pitch q (theta s q)) (pitchD p (theta s p) (rootRate s p).im) p := by
    simpa [pitch,pitchD] using! (((hasDerivAt_id' p).mul (ht.pow 2)).div_const 16)
  exact ⟨(he.add (hc.mul_const _)).add (hd.ofReal_comp.mul_const _),
    (hc.mul_const _).add (hd.ofReal_comp.mul_const _)⟩

theorem wire_ct :
    ContinuousOn (Function.uncurry (wire s)) (spanAt s ×ˢ Icc 0 (Real.pi/2)) ∧
    ContinuousOn (Function.uncurry (speed s)) (spanAt s ×ˢ Icc 0 (Real.pi/2)) := by
  have he := endpoint_ct hs
  have ht := theta_ct hs
  unfold Function.uncurry wire speed arch travel pitch
  constructor <;> fun_prop (disch:=first | exact fun _ h => h.1 | intros;norm_num)

theorem paramSpeed_ct :
    ContinuousOn (Function.uncurry (paramSpeed s)) (coreAt s ×ˢ Icc 0 (Real.pi/2)) ∧
    ContinuousOn (Function.uncurry (crossed s)) (coreAt s ×ˢ Icc 0 (Real.pi/2)) := by
  have he := rootRate_ct hs
  have ht := (theta_ct hs).mono (core_sub s)
  unfold Function.uncurry paramSpeed crossed arch travel pitchD
  constructor <;> fun_prop (disch:=first | exact fun _ h => h.1 | intros;norm_num)
end Lag
