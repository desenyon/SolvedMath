module
public import P.PadRec
public import P.Mode

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F] [Fintype F]
  {p : ℝ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}

theorem solo_cost {u : ℝ} {v : Dist (Cell F)}
    (h : Good p u v) (m : ℕ) (a : 0 ≤ p) (b : p < 1) :
    solo v m ≤ ind (u=1)*(1-p)^m+((1-p)^m)^2 := by
  rcases h.tag with g|g
  · rw [yes g,one_mul]
    exact (solo_le h m a b).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [no (by linarith : u ≠ 1),zero_mul,zero_add]
  rw [solo_rep h m b,← exp_log (sub_pos.mpr b),← exp_nat_mul,← exp_nat_mul,exp_log (sub_pos.mpr b)]
  apply exp_le_exp.mpr
  push_cast
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonpos_left g (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (log_nonpos (sub_nonneg.mpr b.le) (by linarith)))

theorem full_cost (h : ∀ i, Good p (w i) (d i)) (a : 0 ≤ p) (b : p < 1)
    (sm : (1-p)^m ≤ 1/2) (fee : 3*size (Fin n)*((1-p)^m)^2 ≤ 1) :
    exp (-(singles w*(1-p)^m)-1) ≤ pr (table d m) full := by
  have u (i : Fin n) : gap (solo (d i) m) ≤
      ind (w i=1)*(1-p)^m+3*((1-p)^m)^2 := by
    have c := solo_le (h i) m a b
    have q : 0 ≤ solo (d i) m := pow_nonneg (pr_nonneg _ _) _
    linarith only [(gap_bounds q (c.trans sm)).2,solo_cost (h i) m a b,pow_le_pow_left₀ q c 2]
  have j := sum_le_sum (s:=univ) fun i _ => u i
  simp only [sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at j
  have e (i : Fin n) : 1 - solo (d i) m = exp (-(gap (solo (d i) m))) := by
    rw [gap,neg_neg,exp_log (by linarith [solo_le (h i) m a b] : 0 < 1 - solo (d i) m)]
  rw [full_prod]
  change _ ≤ ∏ i, (1 - solo (d i) m)
  simp only [e,← exp_sum,exp_le_exp,sum_neg_distrib]
  unfold size at fee
  unfold singles
  linarith only [fee,j]

theorem pad_bound (h : ∀ i, Good p (w i) (d i)) (a : 0 ≤ p) (b : p ≤ 1)
    (c : p ≤ 1/2) (sm : (1-p)^m ≤ 1/2) (fee : 3*size (Fin n)*((1-p)^m)^2 ≤ 1) :
    ∃ j : ℕ, (j:ℝ) ≤ singles w*(1-p)^m ∧ singles w*(1-p)^m ≤ j+2 ∧
      slicePr d m 0 ≤ exp 3*(j+1)*miss (pad (seed F a b) d j) m*pr (table d m) full := by
  have t := mul_nonneg (singles_pos w) (pow_nonneg (sub_nonneg.mpr b) m)
  obtain ⟨j,l,y,g⟩ := mode_exists _ t
  refine ⟨j,l,y,mode_cancel t y g (full_cost h a (by linarith) sm fee)
    (pr_nonneg _ _) ((count_iter a b c h m j).trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact avg_le _ fun _ => ind_mono fun g => g.1

theorem early_pad {k : ℕ} {b : ℝ} (e : 0 < k)
    (a : slicePr d m 0 ≤ b * pr (table d m) full) : Early d m k b := by
  intro z g
  have v := g.resolve_left e.ne'
  subst z
  have y : score k (0:F) = (fun A : Arr (Cell F) n m => ind (category 0 A)) := by
    funext A
    rw [score,rho,ite_eq_right e.ne',sub_zero,category,Nat.cast_zero,no_vacancies,← ind_and]
    simp only [cover,clear,Bad,target,and_assoc,and_comm]
  rw [y,abs_of_nonneg (avg_nonneg _ fun _ => ind_nonneg _)]
  exact a
