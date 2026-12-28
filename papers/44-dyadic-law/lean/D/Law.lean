module
public import D.Local

@[expose] public section
noncomputable section
namespace Dyadic
open Finset
open scoped Classical
variable {n b q k : ℕ}

def noise (A : Rect n) (x : V (Rows n)) : ℤ :=
  intercept A + draw (fun i => -cofac A i) x

def bad (b : ℕ) (A : Rect n) :=
  #(univ.filter fun i => (cofac A i : F) ≠ 0) ≤ b

theorem conditional (hq : q=2^k) (hb : 0 < b) (a : ℤ) (A : Rect n) :
    |∑ x, err q (noise A x - a)| ≤ Fintype.card (V (Rows n)) *
      (gap q b + if bad b A then (q:ℝ) else 0) := by
  have h : 0 < q := by rw [hq]; positivity
  split
  next g =>
    have u : 0 < gap q b := div_pos (by norm_num) (gap_pos h hb)
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun _ _ => err_le h _).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left u.le) (by positivity)
  next g =>
    rw [add_zero]
    have e (x : V (Rows n)) :
        noise A x - a = intercept A - a + draw (fun i => -cofac A i) x := by
      unfold noise
      ring
    simp_rw [e]
    apply local_bound hq hb
    simp only [Int.cast_neg,neg_ne_zero]
    exact (lt_of_not_ge g).le

theorem mean_bad (hb : 32*b ≤ n) :
    (∑ A : Rect n, if bad b A then (q:ℝ) else 0) ≤
      Fintype.card (Rect n) * (q*n/(2:ℝ)^b) := by
  have z : (2:ℝ)^b * count (bad b : Rect n → Prop) ≤
      (n:ℝ)* Fintype.card (Rect n) := by exact_mod_cast odd_bound hb
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  unfold count at z
  convert mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) q) using 1 <;> ring

abbrev Box (n : ℕ) := Rect n × V (Rows n)

def bound (n q b : ℕ) : ℝ := gap q b + q*n/(2:ℝ)^b

theorem law (hq : q=2^k) (hb : 0 < b) (hn : 32*b ≤ n) (a : ℤ) :
    |∑ p : Box n, err q (noise p.1 p.2 - a)| ≤
      Fintype.card (Box n) * bound n q b := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun A _ => conditional hq hb a A).trans
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,bound]
  rw [_root_.mul_comm (Fintype.card (Rect n) : ℝ) (Fintype.card (V (Rows n)) : ℝ),_root_.mul_assoc,
    _root_.mul_add (Fintype.card (Rect n) : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mean_bad hn) _) (by positivity)
