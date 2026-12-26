module
public import K.Kraus
@[expose] public section
noncomputable section
namespace Shift
open QP Filter Topology

def rescale (x : ℝ) : ℝ :=
  (-16 + 200*x) * (1+3*x)^3 / ((2 + Real.sqrt (1+10*x))^4 * (1+x) * (1+2*x))

theorem rate_eq (m : ℕ) :
    ((m:ℝ)+4)^4 * rate m = rescale (1/((m:ℝ)+1)) := by
  unfold rate denom root tune rescale
  rw [←mul_div_assoc 10 1, mul_one]
  have h := Real.sqrt_nonneg (1+10/((m:ℝ)+1))
  field_simp
  ring

theorem asymptotic :
    Tendsto (fun m : ℕ => ((m:ℝ)+4)^4 * (phi (extMap (tune m) m)).re)
      atTop (𝓝 (-16/81:ℝ)) := by
  have hc : ContinuousAt rescale 0 := by
    unfold rescale
    fun_prop (disch:=norm_num)
  have he : rescale 0 = -16/81 := by norm_num [rescale]
  simp only [formula_phi,Complex.ofReal_re,rate_eq]
  rw [←he]
  exact hc.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
end Shift
