module
public import D.Offset
public import D.Average

@[expose] public section
noncomputable section
namespace Dyadic
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {q b k : ℕ}

def err (q : ℕ) (z : ℤ) : ℝ := (if (q:ℤ) ∣ z then (q:ℝ) else 0) - 1

theorem err_le (hq : 0 < q) (z : ℤ) : |err q z| ≤ (q:ℝ) := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold err
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem err_eq (hq : 0 < q) (z : ℤ) :
    (err q z : ℂ) = ∑ t ∈ freq q, χ q (t*z) := by
  have e := orthogonality hq z
  rw [← sum_erase_add _ _ (mem_range.mpr hq)] at e
  simp only [Nat.cast_zero,zero_mul,χ,Int.cast_zero,zero_div,Complex.exp_zero] at e
  unfold err freq χ
  rw [Complex.ofReal_sub,apply_ite Complex.ofReal,Complex.ofReal_natCast,Complex.ofReal_zero,Complex.ofReal_one,← e,add_sub_cancel_right]

theorem factor (q : ℕ) (v : I → ℤ) (t : ℕ) (x : V I) :
    χ q (t * draw v x) = ∏ i, χ q (t * (digit (x i) * v i)) := by
  unfold draw
  rw [Finset.mul_sum]
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => simp [χ]
  | insert _ _ h ih => rw [sum_insert h,prod_insert h,χ_add,ih]

theorem coin (q : ℕ) (z : ℤ) :
    ∑ u : F, χ q (digit u * z) = 1 + χ q z := by
  have h : (univ : Finset F) = {0,1} := by
    ext u
    simp [two u]
  rw [h,sum_pair (by decide)]
  simp [digit,χ]

theorem transform (q : ℕ) (t : ℕ) (u : ℤ) (v : I → ℤ) :
    ‖∑ x : V I, χ q (t * (u + draw v x))‖ =
      (Fintype.card (V I) : ℝ) * ∏ i, mass q (t*v i) := by
  have e (x : V I) : χ q (t * (u + draw v x)) =
      χ q (t*u) * ∏ i, χ q (digit (x i) * (t*v i)) := by
    rw [_root_.mul_add,χ_add,factor]
    simp_rw [_root_.mul_left_comm (t:ℤ) (digit _) (v _)]
  simp_rw [e]
  rw [← Finset.mul_sum,← Fintype.prod_sum (κ:=fun _ : I => F)
    (fun i z => χ q (digit z * (t*v i)))]
  simp_rw [coin]
  rw [norm_mul,χ_norm,_root_.one_mul,norm_prod,sizeV]
  push_cast
  rw [show (2:ℝ)^Fintype.card I = ∏ _i : I, (2:ℝ) by simp,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mass,norm_div,Complex.norm_two]
  ring

theorem local_bound (hq : q=2^k) (hb : 0 < b) (u : ℤ) (v : I → ℤ)
    (hv : b ≤ #(univ.filter fun i => (v i:F) ≠ 0)) :
    |∑ x : V I, err q (u + draw v x)| ≤ (Fintype.card (V I) : ℝ) * gap q b := by
  have hp : 0 < q := by rw [hq]; positivity
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp_rw [err_eq hp]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  simp_rw [transform]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mass_product hq hb v hv) (by positivity)
