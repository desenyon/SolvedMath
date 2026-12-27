module
public import L.Residue

@[expose] public section
noncomputable section
namespace Lag
open Complex Finset
def drift (x : ℝ) (k : ℕ) := laguerre k (-((2*k+1)*x))
def wind (x : ℝ) (z : ℂ) (k : ℕ) := exp ((2*k+1)*x*z) * (1/z + 1)^k

theorem jump_wind (x : ℝ) (k : ℕ) : Jump (fun z => wind x z k) (drift x k) := by
  let r := (2*k+1:ℝ)*x
  have h := jump_sum (range (k+1))
    (fun j z => (bin k j : ℂ) * (exp (r*z)/z^j))
    (fun j => bin k j * (r^j/fac j))
    (fun j => (jump_pole r j).scale (bin k j))
  have e : drift x k = ∑ j ∈ range (k+1), bin k j * (r^j/fac j) := by
    simp only [drift,laguerre,neg_neg,mul_div_assoc,r]
  rw [e]
  apply h.congr
  intro z _
  rw [wind,add_pow,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold bin r
  push_cast
  rw [div_pow,one_pow,one_pow]
  ring

theorem jump_series (x : ℝ) (s : Finset ℕ) (a : ℕ → ℝ) :
    Jump (fun z => ∑ i ∈ s, (a i:ℂ)*wind x z i) (∑ i ∈ s, a i * drift x i) :=
  jump_sum s _ _ (fun i => (jump_wind x i).scale (a i))

end Lag
