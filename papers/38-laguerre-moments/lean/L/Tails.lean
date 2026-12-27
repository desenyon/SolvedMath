module
public import L.Cut
@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory

def Tails (μ : Measure Packet) :=
  (∀ b : ℕ, (∫ p, p.1.val^b ∂μ) = 2^b * coeffTrace b 0) ∧
  ∀ (b : ℕ) (s : ℝ), s ∈ Ioo 0 4 →
    (∫ p, (if s < p.2.val then p.1.val^b else 0) ∂μ) = 2^b * tailTest b s

theorem layer_trace (i b : ℕ) :
    mean (fun x => layer i b 0 x) =
    2^i * fac b * fac i / fac (b+i) * coeffTrace (b+i) i := by
  simp_rw [layer_formula,zero_add]
  rw [mean_mul,slice_zero]

theorem tail_trace (i b : ℕ) :
    ((i:ℝ)+1) * (∫ s in Ioo (0:ℝ) 4, s^i * tailTest b s) =
    2^(i+1) * fac b * fac (i+1) / fac (b+(i+1)) * coeffTrace (b+(i+1)) (i+1) := by
  rw [←edge_swap,layer_trace]

theorem Tails.moments {μ : Measure Packet} [IsFiniteMeasure μ] (h : Tails μ) : Moments μ := by
  intro b i
  cases i with
  | zero =>
    simp only [pow_zero,mul_one,h.1,fac_zero,add_zero]
    have hb := fp b
    field_simp
  | succ i =>
    rw [packet_swap]
    have e : (∫ s in Ioo (0:ℝ) 4, s^i * ∫ p, (if s < p.2.val then p.1.val^b else 0) ∂μ) =
        ∫ s in Ioo (0:ℝ) 4, 2^b * (s^i * tailTest b s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [h.2 b s hs,mul_left_comm]
    rw [e,integral_const_mul,mul_left_comm,tail_trace,pow_add]
    ring
end Lag
