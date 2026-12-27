module
public import L.Basic

@[expose] public section
noncomputable section
namespace Lag
open Finset Matrix Equiv
open scoped Kronecker

theorem fac_split (a b : ℕ) :
    fac (a+b) ≤ 2^(a+b) * fac a * fac b := by
  have h := bin_fac (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hb : bin (a+b) a ≤ 2^(a+b) := by
    unfold bin
    exact_mod_cast Nat.choose_le_two_pow (a+b) a
  rw [←h]
  gcongr <;> exact (fp _).le

theorem fac_group (m k : ℕ) : fac (m*k) ≤ (2^(m*m):ℝ)^k * fac k^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul]
    refine (fac_split _ _).trans ?_
    have h : m*k+k+m*m*k ≤ (m+1)*(m+1)*k := by nlinarith
    calc
      _ ≤ 2^(m*k+k) * ((2^(m*m):ℝ)^k * fac k^m) * fac k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by positivity)) (fp _).le
      _ = 2^(m*k+k+m*m*k) * fac k^(m+1) := by rw [pow_succ,pow_add,←pow_mul];ring
      _ ≤ _ := by
        rw [←pow_mul]
        have := fp k
        gcongr
        norm_num

theorem pate_growth {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ i j, |A i j| ≤ c) (k : ℕ) :
    pate A k ≤ (2^(m*m) * c^m)^k := by
  have hf := fp k
  rw [pate,transpose_factors,div_le_iff₀ (by positivity),permanent]
  calc
    _ ≤ ∑ _ : Perm (Fin m × Fin k), c^(m*k) := by
      refine sum_le_sum fun σ _ => (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      have e : c^(m*k) = ∏ _ : Fin m × Fin k, c := by simp
      rw [e]
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ?_
      intro i _
      simpa [kroneckerMap_apply,ones] using ha (σ i).1 i.1
    _ = fac (m*k)*c^(m*k) := by simp [Fintype.card_perm,fac]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (fac_group m k) (by positivity : 0 ≤ c^(m*k))).trans_eq ?_
      rw [mul_pow,pow_mul c];ring

theorem pate_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : pate A 0 = 1 := by
  simp [pate,permanent]
end Lag
