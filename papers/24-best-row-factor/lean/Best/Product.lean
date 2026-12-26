module
public import Best.AllRows

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n : ℕ}

theorem feasible_pos {A : Mat n} {σ : Order n} (hs : σ ∈ feasible A) :
    0 < weight A σ := (mem_filter.mp hs).2

theorem eligible {A : Mat n} (ha : ∀ i j, 0 ≤ A i j) {σ : Order n} (hs : σ ∈ feasible A)
    (i : Fin n) : 0 < A i (σ i) :=
  lt_of_le_of_ne (ha _ _) (fun e => (feasible_pos hs).ne' (prod_eq_zero (mem_univ i) e.symm))

theorem row_total {A : Mat n} (ha : ∀ i j, 0 ≤ A i j) {σ : Order n} (hs : σ ∈ feasible A) :
    ∑ i, avg (fun π => log (regular A π σ i)) = log (weight A σ) - log (perm A) := by
  rw [← avg_sum univ (fun π i => log (regular A π σ i))]
  refine Eq.trans ?_ (avg_const (I:=Order n) _)
  congr 1
  funext π
  rw [←total_perm ha]
  exact chain _ _ (fun _ h => feasible_pos h) (ordRank π)
    (fun _ _ h => π.injective (Fin.ext h)) hs

theorem product_log (A : Mat n) (ha : ∀ i j, 0 ≤ A i j) (ne : (feasible A).Nonempty) :
    log (perm A) ≤ ∑ i, log (nguyen (A i)) := by
  have he (i : Fin n) : (active (A i)).Nonempty := by
    obtain ⟨τ,hτ⟩ := ne
    exact ⟨τ i,mem_filter.mpr ⟨mem_univ _,eligible ha hτ i⟩⟩
  have h := sum_le_sum (s:=univ) fun i _ => any_row A ha i (he i)
  rw [sum_comm,sum_comm (s:=univ) (t:=feasible A)] at h
  have hu : ∑ σ ∈ feasible A, weight A σ * log (perm A) ≤
      ∑ σ ∈ feasible A, weight A σ * ∑ i, log (nguyen (A i)) := by
    apply sub_nonpos.mp
    rw [←sum_sub_distrib]
    refine le_trans ?_ (sub_nonpos.mpr h)
    rw [←sum_sub_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro σ hs
    rw [←mul_sum,←mul_sum,row_total ha hs,sum_sub_distrib]
    unfold weight
    rw [log_prod (fun i _ => (eligible ha hs i).ne')]
    ring
  rw [←sum_mul,←sum_mul,total_perm ha] at hu
  have hp : 0 < perm A := by
    rw [←total_perm ha]; exact sum_pos (fun _ h => feasible_pos h) ne
  exact (mul_le_mul_iff_right₀ hp).mp hu

theorem nguyen_nn {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) : 0 ≤ nguyen b := by
  by_cases he : (active b).Nonempty
  · exact (nguyen_pos hb he).le
  · exact (zero_row hb he).ge

theorem product_bound (A : Mat n) (ha : ∀ i j, 0 ≤ A i j) :
    perm A ≤ ∏ i, nguyen (A i) := by
  by_cases ne : (feasible A).Nonempty
  · have hp : 0 < perm A := by
      rw [←total_perm ha]; exact sum_pos (fun _ h => feasible_pos h) ne
    have hg (i : Fin n) : 0 < nguyen (A i) := by
      obtain ⟨σ,hσ⟩ := ne
      exact nguyen_pos (ha i) ⟨σ i,mem_filter.mpr ⟨mem_univ _,eligible ha hσ i⟩⟩
    have h := exp_le_exp.mpr (product_log A ha ne)
    rw [exp_log hp,exp_sum] at h
    simpa only [fun i => exp_log (hg i)] using h
  · rw [←total_perm ha,not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact prod_nonneg fun i _ => nguyen_nn (ha i)

theorem nguyen_valid : Valid (fun _ b => nguyen b) := by
  refine ⟨fun _ _ h => nguyen_nn h,?_,fun _ => product_bound⟩
  intro r s b d hb h
  change nguyen b = nguyen d
  by_cases he : (active b).Nonempty
  · obtain ⟨a,ha,hp,_⟩ := strip hb
    have hn : Nonempty (Fin (active b).card) := ⟨⟨0,card_pos.mpr he⟩⟩
    rw [nguyen_pad ha hp,nguyen_pad ha (pad_trans hp h)]
  · have hz : ∑ j, b j = 0 := sum_eq_zero fun i _ => le_antisymm
      (le_of_not_gt fun p => he ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩) (hb _)
    have hd : ∑ j, d j = 0 := (pad_sum h).symm.trans hz
    simp [nguyen,hz,hd]
end Best
