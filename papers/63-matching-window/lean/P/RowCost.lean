module
public import P.Spill

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}
  {p : ℝ} {d : Fin n → Dist (Cell F)} {w : Fin n → ℝ}

theorem inc_bound {v : Dist (Cell F)} {u : ℝ} (h : Good p u v) (m : ℕ)
    (a : 0 ≤ p) (s : p ≤ 1/2) :
    inc v m ≤ ((1-p)^m*(2*p))*u := by
  have b : gap p ≤ 2*p :=
    (gap_bounds a s).2.trans (by nlinarith)
  rw [inc_eq,h.none,mul_assoc]
  apply mul_le_mul (solo_le h m a (by linarith)) _ _ (pow_nonneg (by linarith) _)
  · rw [blank]
    linarith only [add_one_le_exp (-(gap p*u)),
      mul_le_mul_of_nonneg_right b (by linarith [h.low] : 0 ≤ u)]
  · rw [← h.none]
    exact sub_nonneg.mpr (pr_le _ _)

theorem inc_total (h : ∀ i, Good p (w i) (d i)) (m : ℕ)
    (a : 0 ≤ p) (s : p ≤ 1/2) :
    ∑ i, inc (d i) m ≤ (1-p)^m*(2*p)*total w := by
  rw [total,mul_sum]
  exact sum_le_sum fun i _ => inc_bound (h i) m a s

omit [Field F] in
theorem solo_cap (v : Dist (Cell F)) (m : ℕ) : solo v m ≤ 1 :=
  pow_le_one₀ (pr_nonneg _ _) (pr_le _ _)

omit [Field F] in
theorem full_delta (d : Fin n → Dist (Cell F)) (m : ℕ) :
    pr (table d (m+1)) full - pr (table d m) full ≤ ∑ i, inc (d i) m := by
  rw [full_prod,full_prod]
  exact perturb univ (fun i => 1-solo (d i) m) (fun i => 1-solo (d i) (m+1))
    (fun i => sub_nonneg.mpr (solo_cap _ _)) (fun i => sub_nonneg.mp (inc_pos _ _))
    (fun i => sub_le_self _ (pow_nonneg (pr_nonneg _ _) _))

theorem ticket_eq (d : Fin (n+1) → Dist (Cell F)) (i : Fin (n+1)) :
    ticket d m i = (pr (d i) clean * solo (d i) m) *
      ∏ j ∈ univ.erase i, (1-solo (d j) m) := by
  rw [ticket,alone_prob,full_prod,← punctured _ i,mul_assoc]
  rfl

theorem unused {w : Fin (n+1) → ℝ} {d : Fin (n+1) → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (m : ℕ) (a : 0 ≤ p) (s : p ≤ 1/2) :
    pr (table d (m+1)) full - (pr (table d m) full + ∑ i, ticket d m i) ≤
      ((1-p)^m*(2*p)*total w)^2 + (n+1:ℝ)*((1-p)^m)^2 := by
  simp only [full_prod,ticket_eq]
  refine (second_diff (fun i => 1-solo (d i) m) (fun i => 1-solo (d i) (m+1))
    (fun i => pr (d i) clean * solo (d i) m)
    (fun i => sub_nonneg.mpr (solo_cap _ _)) (fun i => sub_nonneg.mp (inc_pos _ _))
    (fun i => sub_le_self _ (pow_nonneg (pr_nonneg _ _) _)) (fun _ => clean_le _ _)).trans ?_
  apply add_le_add
  · exact pow_le_pow_left₀ (sum_nonneg fun i _ => inc_pos (d i) m) (inc_total h m a s) 2
  simpa only [inc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    sum_le_sum (s:=univ) fun i _ => leakage (h i) m a (by linarith)
