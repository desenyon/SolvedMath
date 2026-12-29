module
public import P.Discount

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n : ℕ} {D : Data} {N P : ℝ} {w : Fin (n+1) → ℝ}

theorem cut_sum (i : Fin (n+1)) (w : Fin (n+1) → ℝ) :
    ∑ j, cut i w j = (∑ j, w j) - w i := by
  have t := sum_comp (swap 0 i) w
  rw [Fin.sum_univ_succ,swap_apply_left] at t
  exact eq_sub_of_add_eq' t

theorem cut_total (i : Fin (n+1)) (w : Fin (n+1) → ℝ) :
    total (cut i w) = total w - w i := cut_sum i w

theorem cut_square (i : Fin (n+1)) (w : Fin (n+1) → ℝ) :
    sqWt (cut i w) = sqWt w - (w i)^2 := cut_sum i (fun j => (w j)^2)

theorem wt_small (r : Ready D) (g : D.squareFee w ≤ 1) (i : Fin (n+1)) :
    D.l*w i ≤ 1/D.L := by
  have q : (w i)^2 ≤ sqWt w :=
    single_le_sum (f:=fun j => (w j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [squareFee,div_le_iff₀ (mul_pos (sq_pos_of_pos r.Np) r.lp),one_mul] at g
  have y := le_of_sq_le_sq (q.trans (g.trans r.maxsq)) r.Bp.le
  rw [le_div_iff₀ r.Lp]
  linarith only [r.charge,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y r.lp.le)
    r.Lp.le]

def bank (D : Data) (N P : ℝ) (w : Fin n → ℝ) :=
  P*(D.squareFee w+D.l*(N-total w))

theorem bank_cut (r : Ready D) (g : D.squareFee w ≤ 1) (i : Fin (n+1))
    (pp : 0 ≤ P) :
    bank D N P (cut i w) ≤ bank D N P w + P*(1/D.L) := by
  have q : D.squareFee (cut i w) ≤ D.squareFee w := by
    rw [squareFee,squareFee,cut_square]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) r.lp.le)
  unfold bank
  rw [cut_total]
  linarith only [mul_le_mul_of_nonneg_left (wt_small r g i) pp,mul_le_mul_of_nonneg_left q pp]

def fee (D : Data) (P : ℝ) (w : Fin n → ℝ) (i j : Fin n) :=
  (2*P/(D.N^2*D.l))*w i*w j

theorem bank_pair (D : Data) (N P : ℝ) (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) :
    bank D N P (reduceWt e w) =
      bank D N P w + fee D P w (e (Fin.succ 0)) (e 0) := by
  rw [bank,bank,reduce_total,squareFee,squareFee,reduce_sq,fee]
  ring

theorem fee_mean [NeZero n] (r : Ready D) (w : Fin n → ℝ) (g : 0 ≤ total w)
    (u : total w ≤ D.N) (y : D.N/2 ≤ size (Fin n)) (pp : 0 ≤ P) :
    blend (flat _) (fee D P w) ≤ 8*P/D.N := by
  have pos := size_pos (Fin n)
  have a := r.Np
  have l := r.lp
  have e : total w / size (Fin n) ≤ 2 := by rw [div_le_iff₀ pos];linarith
  have b : 1 ≤ D.N*D.l := by linarith only [r.eq,r.top,r.big]
  have j : 1/(D.N^2*D.l) ≤ 1/D.N := by
    rw [div_le_div_iff₀ (by positivity) a]
    nlinarith [mul_le_mul_of_nonneg_left b a.le]
  unfold blend fee
  simp only [avg_mul,avg_rmul]
  rw [flat_sum]
  change 2*P/(D.N^2*D.l)*(total w/size (Fin n))*(total w/size (Fin n)) ≤ _
  have q := pow_le_pow_left₀ (div_nonneg g pos.le) e 2
  have m := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*P/(D.N^2*D.l) by positivity)
  simp only [div_eq_mul_inv] at j m ⊢
  linarith only [m,mul_le_mul_of_nonneg_left j pp]
