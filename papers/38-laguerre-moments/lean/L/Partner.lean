module
public import L.Current
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex Set

def gain (Z : ℝ → ℂ) (m l b : ℝ) := flow (drive m l) Z b

def Check (Z : ℝ → ℂ) (m l b V : ℝ) : Prop :=
  0 < (Z b).re ∧ ∃ (dz : ℂ) (B U E : ℝ),
    HasDerivAt Z dz b ∧ (Z b).im = b*l*B ∧ dz.re = b*U ∧ dz.im = l*E ∧
    Target (l^2) (Z b).re ‖Z b‖ (realRate (l^2) m B U E)
      (l^2*B*imagRate (b^2) m (Z b).re U E) V

variable {Z : ℝ → ℂ} {b m l V : ℝ}

theorem Check.rate (h : Check Z m l b V) (hb : 0 < b) :
    ∃ c, HasDerivAt (gain Z m l) c b ∧ b*((1-2*l^2)*fee V) ≤ c := by
  obtain ⟨hz,dz,B,U,E,hd,hi,hu,he,hc⟩ := h
  rw [←current_re hb hi hu he m,←current_im hb (rfl : (Z b).re = (Z b).re) hi hu he m] at hc
  exact ⟨_,flow_deriv hb (drive_deriv b l m) hd hz,
    mul_le_mul_of_nonneg_left (hc.deriv hz) hb.le⟩

theorem gain_pos (hl : |b*l*m| ≤ 1) (hz : 0 < (Z b).re) :
    0 < gain Z m l b := by
  have hv := sqrt_re_pos hz
  have hi : |(Z b).sqrt.im| < (Z b).sqrt.re := by
    apply (sq_lt_sq₀ (abs_nonneg _) hv.le).mp
    rw [sq_abs,sq,sq]
    linarith [(sqrt_components (Z b)).1]
  have hh : 0 < (Z b).sqrt.re - (b*l*m)*(Z b).sqrt.im := by
    apply sub_pos.mpr
    apply (le_abs_self _).trans_lt
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans_lt hi
  rw [gain,flow,drive,div_re,←add_div]
  refine div_pos ?_ (normSq_pos.mpr (sqrt_nonzero hz))
  simpa [sub_eq_add_neg] using hh

theorem paired {Y : ℝ → ℂ} {k : ℝ} {v : ℝ → ℝ}
    (he : l^2+k^2=1) (hx : ∀ b ∈ Ioo 0 Real.pi, Check Z m l b (v b))
    (hy : ∀ b ∈ Ioo 0 Real.pi, Check Y m k b (v b)) :
    MonotoneOn (fun b => gain Z m l b + gain Y m k b) (Ioo 0 Real.pi) := by
  let f := fun b => gain Z m l b + gain Y m k b
  have hd (b) (hb : b ∈ Ioo 0 Real.pi) : ∃ c, HasDerivAt f c b ∧ 0 ≤ c := by
    obtain ⟨a,ha,ha'⟩ := (hx b hb).rate hb.1
    obtain ⟨d,hd,hd'⟩ := (hy b hb).rate hb.1
    refine ⟨_,ha.add hd,?_⟩
    linarith only [ha',hd',congrArg (fun u => u * (b*fee (v b))) he]
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro b hb
    exact (hd b hb).choose_spec.1.continuousAt.continuousWithinAt
  · intro b hb
    exact (hd b (interior_subset hb)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro b hb
  obtain ⟨c,hc,hc'⟩ := hd b (interior_subset hb)
  exact hc.deriv.symm ▸ hc'

end Lag.Cert
