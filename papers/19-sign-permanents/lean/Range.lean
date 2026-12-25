module
public import Range.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
namespace SignRange
open Finset Real Asymptotics Filter

theorem pos (n : ℕ) : 1 ≤ #(values n) := by
  apply card_pos.mpr
  exact ⟨_,values_iff.mpr ⟨(Matrix.of fun _ _ => (1:ℤ)),fun _ _ => Or.inl rfl,rfl⟩⟩

theorem quantitative (n : ℕ) (hn : 4096 ≤ n) :
    n^n ≤ #(values n)^256 ∧ #(values n) ≤ 2*n.factorial+1 :=
  ⟨lower n hn,upper n⟩

theorem logarithms (n : ℕ) (hn : 4096 ≤ n) :
    n*log n ≤ 256*log #(values n) ∧ log #(values n) ≤ 2*(n*log n) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hh : (0:ℝ)< #(values n) := by exact_mod_cast pos n
  have e : #(values n) ≤ n^(2*n) := by
    rw [Nat.mul_comm,pow_mul]
    have h := Nat.factorial_le_pow n
    have h1 : 3≤n^n := (show 3≤n by omega).trans
      (by simpa using Nat.pow_le_pow_right (show 0<n by omega) (show 1≤n by omega))
    apply (upper n).trans
    nlinarith
  have hlo := Real.log_le_log (pow_pos hp n)
    (show (n:ℝ)^n ≤ (#(values n):ℝ)^256 by exact_mod_cast lower n hn)
  have hup := Real.log_le_log hh (show (#(values n):ℝ)≤(n:ℝ)^(2*n) by exact_mod_cast e)
  rw [log_pow,log_pow] at hlo
  rw [log_pow] at hup
  push_cast at *
  exact ⟨hlo,by linarith⟩

theorem order :
    (fun n : ℕ => log #(values n)) =Θ[atTop] (fun n => n*log n) := by
  have h (n : ℕ) (hn : 4096≤n) :
      ‖log #(values n)‖ ≤ 2*‖(n:ℝ)*log n‖ ∧
      ‖(n:ℝ)*log n‖ ≤ 256*‖log #(values n)‖ := by
    have ha : 0≤log #(values n) := log_nonneg (by exact_mod_cast pos n)
    have hb : 0≤log n := log_nonneg (by exact_mod_cast (show 1≤n by omega))
    rw [Real.norm_of_nonneg ha,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hb)]
    exact (logarithms n hn).symm
  exact ⟨isBigO_iff.mpr ⟨2,(eventually_ge_atTop 4096).mono fun n hn => (h n hn).1⟩,
    isBigO_iff.mpr ⟨256,(eventually_ge_atTop 4096).mono fun n hn => (h n hn).2⟩⟩
end SignRange
