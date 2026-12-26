module
public import K.Exact
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder

def tune (m : ℕ) : ℝ := 10 / (m+1:ℝ)
def denom (m : ℕ) : ℝ :=
  (2+root (tune m))^4 * (m+1:ℝ) * (m+2:ℝ) * (m+3:ℝ) * (m+4:ℝ)
def rate (m : ℕ) : ℝ := (-16+200/(m+1:ℝ)) / denom m

theorem tune_pos (m : ℕ) : 0 < tune m := by unfold tune; positivity

theorem reduced (m : ℕ) : bracket m (tune m) = -16 + 200/(m+1:ℝ) := by
  unfold bracket tune
  field_simp
  ring

theorem formula_phi (m : ℕ) :
    phi (extMap (tune m) m) = (rate m:ℂ) := by
  have hp : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [phi_gamma,gm (tune_pos m),reduced,Nat.add_comm 4 m]
  unfold rate denom
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  field_simp
  ring

theorem denom_pos (m : ℕ) : 0 < denom m := by
  have := root_pos (tune_pos m)
  unfold denom
  positivity

theorem limit_bound {m : ℕ} (hm : 12 ≤ m) :
    denom m ≤ 256 * (4+(m:ℝ))^4 := by
  have h : 12 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : tune m ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < m+1)).mpr (by linarith)
  have hz : 2 + root (tune m) ≤ 4 := by
    have hp := tune_pos m
    have e : root (tune m)^2 = 1 + tune m := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (root (tune m)-2)]
  have hp := root_pos (tune_pos m)
  calc
    denom m ≤ (4:ℝ)^4 * (4+(m:ℝ)) * (4+(m:ℝ)) * (4+(m:ℝ)) * (4+(m:ℝ)) := by
      unfold denom
      gcongr ?_ ^ 4 * ?_ * ?_ * ?_ * ?_ <;> linarith
    _ = _ := by ring

theorem negative_rate {m : ℕ} (hm : 12 ≤ m) :
    rate m ≤ -(1 / (512 * ((4:ℝ)+m)^4)) := by
  have h : 12 ≤ (m:ℝ) := by exact_mod_cast hm
  have e : 200/((m:ℝ)+1) ≤ 31/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  calc
    rate m ≤ (-1/2)/denom m := div_le_div_of_nonneg_right (by linarith) (denom_pos m).le
    _ = -(1/(2*denom m)) := by ring
    _ ≤ _ := by
      have := denom_pos m
      apply neg_le_neg
      exact one_div_le_one_div_of_le (by positivity) (by linarith [limit_bound hm])
end Shift
