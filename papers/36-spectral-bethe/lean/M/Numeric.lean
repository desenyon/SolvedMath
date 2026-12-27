module
public import M.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Spectral.Cert
open Real Finset

def horner (x : ℚ) : ℚ :=
  1 + x*(1 + x/2*(1 + x/3*(1 + x/4*(1 + x/5*(1 + x/6*(1 + x/7*(1 + x/8*(1 + x/9))))))))
    + x^10*(11/36288000)

def upper (x : ℚ) := horner (x/16)^16

theorem horner_eq (x : ℚ) :
    (horner x : ℝ) = (∑ m ∈ range 10, (x : ℝ)^m / m.factorial) +
      |(x : ℝ)| ^ 10 * ((10:ℕ).succ / ((10:ℕ).factorial * (10:ℝ))) := by
  rw [Even.pow_abs (by decide : Even 10)]
  unfold horner
  push_cast
  norm_num [Finset.sum_range_succ,Nat.factorial]
  ring

theorem exp_upper {x : ℚ} (hx : -16 ≤ x) (hu : x ≤ 16) : exp x ≤ (upper x : ℝ) := by
  have hw : |((x/16 : ℚ) : ℝ)| ≤ 1 := by
    have hl : -(16 : ℝ) ≤ x := by exact_mod_cast hx
    have hh : (x:ℝ) ≤ 16 := by exact_mod_cast hu
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := (le_abs_self _).trans (Real.exp_bound hw (by decide : 0 < 10))
  have h' : exp ((x/16 : ℚ) : ℝ) ≤ (horner (x/16) : ℝ) := by
    rw [horner_eq]; linarith
  have he := pow_le_pow_left₀ (exp_pos _).le h' 16
  rw [←exp_nat_mul] at he
  unfold upper
  push_cast at *
  convert he using 2
  ring

abbrev Good (x : ℚ) := -16 ≤ x ∧ x ≤ 16

abbrev Encloses (x l h : ℚ) := Good x ∧ upper x ≤ h ∧ l * upper (-x) ≤ 1

theorem exp_enclose {x l h : ℚ} (he : Encloses x l h) :
    (l:ℝ) ≤ exp x ∧ exp x ≤ (h:ℝ) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := he
  refine ⟨?_,(exp_upper h1 h2).trans (by exact_mod_cast h3)⟩
  have ht := exp_upper (x:=-x) (by linarith) (by linarith)
  rw [Rat.cast_neg,exp_neg] at ht
  by_cases e : (l:ℝ) ≤ 0
  · exact e.trans (exp_pos _).le
  rw [←div_le_one (exp_pos _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left ht (le_of_not_ge e)).trans (by exact_mod_cast h4)

abbrev LogBox (x l h : ℚ) := Good l ∧ Good (-h) ∧ upper l ≤ x ∧ x * upper (-h) ≤ 1

theorem log_box {x l h : ℚ} (he : LogBox x l h) :
    (l:ℝ) ≤ log x ∧ log x ≤ (h:ℝ) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := he
  have hh : exp l ≤ (x:ℝ) := (exp_upper a b).trans (by exact_mod_cast e)
  have hx := (exp_pos _).trans_le hh
  refine ⟨(le_log_iff_exp_le hx).mpr hh,(log_le_iff_le_exp hx).mpr ?_⟩
  have ht := exp_upper c d
  rw [Rat.cast_neg,exp_neg] at ht
  rw [←div_le_one (exp_pos _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left ht hx.le).trans (by exact_mod_cast f)

end Spectral.Cert
