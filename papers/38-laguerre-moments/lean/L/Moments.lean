module
public import L.Truncated
public import L.Reflect
public import L.Series
public import L.Reduction

@[expose] public section
noncomputable section
namespace Lag
open Finset MeasureTheory

def Moments (μ : Measure Packet) :=
  ∀ (b i : ℕ), (∫ p, p.1.val^b * p.2.val^i ∂μ) =
    2^(b+i) * fac b * fac i / fac (b+i) * coeffTrace (b+i) i

theorem trace_signed {d : ℝ} (hd : d^2=1) (k n : ℕ) :
    ∑ i ∈ range (n+1), freq d k ^ i / fac i * coeffTrace n i = d^n * central k n := by
  rw [←trace_series]
  have hp : traceArc (fun z => Complex.exp ((↑(2*(k:ℝ)+1):ℂ)*z) * spectral n z) =
      central k n := by push_cast; exact trace_exp_pos k n
  have he : d = 1 ∨ d = -1 := sq_eq_one_iff.mp hd
  rcases he with rfl|rfl
  · rw [freq,mul_one,one_pow,one_mul,hp]
  · rw [freq,mul_neg_one,trace_reflect,hp]

variable {μ : Measure Packet} [IsFiniteMeasure μ]

theorem coords_int (b i : ℕ) : Integrable (fun p : Packet => p.1.val^b * p.2.val^i) μ :=
  (show Continuous (fun p : Packet => p.1.val^b * p.2.val^i) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Moments.law (h : Moments μ) : CoeffLaw μ := by
  intro d hd k n
  let q := freq d k
  let c := fun i => q^i/(fac i^2 * fac (n-i))
  have e (p : Packet) : mixedTerm (freq d k) p.1.val p.2.val n =
      ∑ i ∈ range (n+1), c i * (p.1.val^(n-i) * p.2.val^i) := by
    unfold mixedTerm
    refine sum_congr rfl fun i _ => ?_
    unfold c q bt
    rw [mul_pow]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (coords_int _ _).const_mul _),mul_pow,
    show central k n * (2^n*d^n / fac n) = 2^n / fac n * (d^n * central k n) by ring,
    ←trace_signed hd k n,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,h,Nat.sub_add_cancel (mem_range_succ_iff.mp hi)]
  have hf := fp i
  have hg := fp (n-i)
  have hh := fp n
  unfold c q
  field_simp

theorem Moments.interior (h : Moments μ) (m : ℕ) : Interior m := h.law.joint.interior m
end Lag
