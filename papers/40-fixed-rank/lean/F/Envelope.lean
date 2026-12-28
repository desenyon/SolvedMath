module
public import F.Smooth

@[expose] public section
noncomputable section
namespace Fixed
open Real Set MeasureTheory Finset

def damp (x v : ℝ) := exp (-(x^2/v))
def mass (p : ℕ) (x : ℝ) := ∫ v in Ioi 0, g p v * damp x v

theorem damp_range (x : ℝ) {v : ℝ} (hv : 0 < v) : damp x v ∈ Icc (0:ℝ) 1 :=
  e_range (by positivity)
