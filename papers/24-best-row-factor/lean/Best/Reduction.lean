module
public import Best.Profile

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {k n : ℕ} {a x : Fin k → ℝ} {c e : ℝ}

theorem base_sum (D : Table a x n) (c e : ℝ) :
    ∑ i, base D (c-e) i = ∑ i, base D c i - D.M.card * e := by
  have eq (i : Fin n) : base D (c-e) i = base D c i - if i ∈ D.M then e else 0 := by
    by_cases h : i ∈ D.M <;> simp [base,h]
  simp only [eq,sum_sub_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]

theorem special_valid (ha : ∀ t, 0 < a t)
    (h : ∀ n (D : Table a x n), (live D).Nonempty →
      log (perm D.A) ≤ ∑ i, base D c i - D.M.card * e) :
    Valid (special a (c-e)) := by
  refine ⟨fun _ b => special_nn a _ b, fun _ hpad => special_pad ha _ hpad, ?_⟩
  intro n A hA
  obtain ⟨D,rfl,hm⟩ := make_table a x ha A hA
  by_cases hl : (live D).Nonempty
  · have hp : 0 < perm D.A := by rw [←sum_live D]; exact sum_pos (live_weight D) hl
    have hi (i : Fin n) : exp (base D (c-e) i) = special a (c-e) n (D.A i) := by
      by_cases hy : i ∈ D.M
      · simp [base,hy,special,(hm i).mp hy]
      · obtain ⟨σ,hσ⟩ := hl
        have hs : 0 < ∑ j, D.A i j := ((live_iff D σ).mp hσ i).trans_le
          (single_le_sum (fun j _ => D.nn i j) (mem_univ _))
        simp [base,hy,special,(hm i).not.mp hy,exp_log hs]
    have he := exp_le_exp.mpr (h n D hl)
    rw [exp_log hp,←base_sum,exp_sum] at he
    simpa only [hi] using he
  · rw [←sum_live D,not_nonempty_iff_eq_empty.mp hl,sum_empty]
    exact prod_nonneg fun i _ => special_nn a _ _ (hA i)

theorem at_R [Nonempty (Fin k)] (ha : ∀ t, 0 < a t) :
    ∃ N : Factor, Valid N ∧ N k a = R a := by
  obtain ⟨y,d,h⟩ := balance (fun t => log (a t))
  have hb : balanced a y d := h
  refine ⟨special a (d-0),special_valid (x:=y) ha ?_,?_⟩
  · intro n D hn
    rw [mul_zero,sub_zero]
    refine universal D hb hn (z:=0) ?_ |>.trans (by simp)
    intro σ hσ
    exact sum_nonneg fun i _ => by
      have hh := avg_le (f:=fun _ => 0) (fun π => gap_nn D π hσ i)
      rwa [avg_const] at hh
  · rw [special_self,balanced_R hb,sub_zero]

theorem strict_improvement (ha : ∀ t, 0 < a t) (hk : 3 ≤ k) (hv : varied a) :
    ∃ N : Factor, Valid N ∧ N k a < R a := by
  have hn : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨y,d,h⟩ := balance (fun t => log (a t))
  have hb : balanced a y d := h
  obtain ⟨δ,hd⟩ := floor_exists a y
  refine ⟨special a (d - rebate k δ),special_valid (x:=y) ha
    (fun _ D => marked_bound D hk hb hd hv),?_⟩
  rw [special_self,balanced_R hb,exp_lt_exp]
  exact sub_lt_self _ (rebate_pos hk hd.1)

end Best
