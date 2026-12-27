module
public import M.Scale

@[expose] public section
noncomputable section
namespace Remainder
open Finset Real

def reserve : ℝ := exp 1000000000

def fee (s : ℕ) : ℝ := 1000000000 / s

def mass (l s : ℕ) : ℝ := 1 + (1+s:ℝ)*(side l s + side l s + axis l s)^s

variable {s l : ℕ}

theorem exp_decay (hs : 1 ≤ s) :
    (1+s:ℝ)*exp (-(√s/8)) ≤ fee s - fee (s+1) := by
  have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have a := pow_div_factorial_le_exp (√s/8) (by positivity) 6
  rw [div_pow,show (√(s:ℝ))^6 = (s:ℝ)^3 by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_sqrt (by positivity)]] at a
  norm_num [Nat.factorial] at a
  have b : (1+s:ℝ)^2*s ≤ 4*(s:ℝ)^3 := by
    calc
      _ ≤ (2*(s:ℝ))^2*s := by gcongr; linarith
      _ = _ := by ring
  unfold fee
  rw [exp_neg]
  push_cast
  field_simp
  linarith only [a,b,show 0 ≤ (s:ℝ)^3 by positivity]

theorem mass_nn (hs : 1 ≤ s) (sl : s ≤ l) : 0 ≤ mass l s := by
  have := axis_pos hs sl
  have := side_nn l s
  unfold mass
  positivity

theorem mass_le (hs : 1 ≤ s) (sl : s ≤ l) :
    mass l s ≤ exp (fee s - fee (s+1)) := by
  have sp : (0:ℝ) < s := by exact_mod_cast hs
  have a : side l s + side l s + axis l s ≤ exp (-(1/√s/8)) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold side axis
    linarith [(drop_bounds hs sl).1]
  have sn := side_nn l s
  have an := axis_pos hs sl
  have b := pow_le_pow_left₀ (by positivity) a s
  rw [←exp_nat_mul,show (s:ℝ) * -(1/√s/8) = -(√s/8) by
    field_simp; rw [sq_sqrt sp.le]] at b
  have c := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 1+s by positivity)
  unfold mass
  linarith only [c,exp_decay hs,add_one_le_exp (fee s - fee (s+1))]

theorem reserve_bound (hl : 1 ≤ l) : (∏ s ∈ Icc 1 l, mass l s) ≤ reserve := by
  calc
    _ ≤ ∏ s ∈ Icc 1 l, exp (fee s - fee (s+1)) :=
      Finset.prod_le_prod₀ (fun s hs => mass_nn (mem_Icc.mp hs).1 (mem_Icc.mp hs).2)
        fun s hs => mass_le (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    _ ≤ _ := by
      rw [←exp_sum, reserve, exp_le_exp]
      have z := sum_Icc_sub hl (fun s => -fee s)
      simp only [neg_sub_neg] at z
      rw [z]
      unfold fee
      push_cast
      linarith [show 0 ≤ (1000000000:ℝ)/(l+1) by positivity]

end Remainder
