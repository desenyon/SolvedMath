module
public import P.Charge

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {D : Data} {p M : ℝ} {n m : ℕ} {w : Fin n → ℝ}
  {F : Type} [Field F] [Fintype F] {d : Fin n → Dist (Cell F)}

theorem gap_cost (r : Ready D) (v : 0 ≤ p) (s : p ≤ 1/2)
    (l : D.l = rate p) (a : 0 ≤ M) (b : M ≤ D.N) :
    (gap p-D.l)*M ≤ 1/D.C := by
  have z : gap p-D.l ≤ 3*p^2 := by rw [l,rate];linarith only [(gap_bounds v s).2]
  have u : p ≤ 2*D.l := by rw [l,rate];nlinarith
  have i : (gap p-D.l)*M ≤ (3*(2*D.l)^2)*D.N :=
    mul_le_mul (z.trans (by gcongr)) b a (by positivity)
  apply i.trans
  apply le_trans _ (one_div_le_one_div_of_le r.Cp r.top)
  rw [le_div_iff₀ r.Lp]
  linarith only [r.slow,congrArg (fun t => t*(D.l*D.L)) r.eq]

theorem tail_cost (r : Ready D) (z : Interior D w) (v : 0 ≤ p) (s : p ≤ 1/2)
    (l : D.l = rate p) :
    tail D w - blank p (total w) ≤ 2/D.C*D.u := by
  have u : tail D w ≤ D.u := (z.layer r).last
  let B := 1/(D.l*size (Fin n)) - D.l*total w
  let J := -(gap p*total w)
  have j : B-J ≤ 2/D.C := by
    have q := one_div_le_one_div_of_le r.Cp z.room.thick
    have t := gap_cost r v s l (z.total_pos r).le z.sum
    unfold B J
    simp only [div_eq_mul_inv] at q t ⊢
    linarith only [q,t]
  apply le_trans _ (mul_le_mul_of_nonneg_left u (div_nonneg (by norm_num) r.Cp.le))
  change exp B-exp J ≤ 2/D.C*exp B
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (J-B)) (exp_pos B).le
  rw [← exp_add,sub_add_cancel] at e
  linarith only [e,mul_le_mul_of_nonneg_right j (exp_pos B).le]

theorem miss_pos (d : Fin n → Dist (Cell F)) (m : ℕ) :
    0 ≤ miss d m := pr_nonneg _ _

theorem abatement (r : Ready D) (z : Interior D w) (v : 0 ≤ p) (s : p ≤ 1/2)
    (l : D.l = rate p) (h : ∀ i, Good p (w i) (d i)) (m : ℕ) :
    blocked p (total w) m + tail D w*(1-pr (entries (bareLaw d m)) Bad) ≤
      blocked p (total w) (m+1) + 2/D.C*D.u := by
  have a := sub_nonneg.mpr (pr_le (entries (bareLaw d m)) Bad)
  have b := sub_le_self 1 (pr_nonneg (entries (bareLaw d m)) Bad)
  have c := tail_cost r z v s l
  have o : 0 ≤ 2/D.C*D.u := mul_nonneg (div_nonneg (by norm_num) r.Cp.le)
    (div_nonneg (exp_pos _).le r.Np.le)
  have e := (mul_le_mul_of_nonneg_right c a).trans (mul_le_of_le_one_right o b)
  have q := mul_nonneg (show 0 ≤ blank p (total w) from (exp_pos _).le) (miss_pos d m)
  rw [blocked_step,block_split h]
  rw [block_split h] at e
  linarith only [e,q]
