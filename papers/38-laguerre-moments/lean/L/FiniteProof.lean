module
public import L.Fields
public import L.Borders
public section
namespace Lag.Cert
open Set Pack
theorem finite_proof : ∀ u ∈ Icc (0:ℝ) 9, ∀ x ∈ Ioo 0 (Real.pi^2), ∀ t ∈ Icc 0 1,
    smallRule u x t := compact normal_all borders
end Lag.Cert
