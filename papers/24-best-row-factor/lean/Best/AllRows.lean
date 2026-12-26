module
public import Best.Question

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ} {a x : Fin k → ℝ}

def ordRank (π : Order n) (i : Fin n) := (π i).val
def feasible (A : Mat n) := univ.filter fun σ => 0 < weight A σ
def regular (A : Mat n) (π σ : Order n) (i : Fin n) :=
  chance (feasible A) (weight A) (prior (ordRank π) i) σ i

theorem total_perm {A : Mat n} (ha : ∀ i j, 0 ≤ A i j) :
    ∑ σ ∈ feasible A, weight A σ = perm A := by
  refine sum_subset (filter_subset _ _) ?_
  intro σ _ hs
  have hn : ¬0 < weight A σ := fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact le_antisymm (not_lt.mp hn) (prod_nonneg fun i _ => ha _ _)

theorem all_bound (D : Table a x n) (π : Order n) {i : Fin n} (hi : i ∈ D.M) :
    ∑ σ ∈ live D, weight D.A σ * (ref D π σ i / regular D.A π σ i) ≤ perm D.A := by
  classical
  rw [←sum_live D]
  unfold regular
  refine refine_bound _ _ (live_weight D) _ i (fun σ => ref D π σ i) ?_
  intro σ hs
  refine ⟨fun j => if j ∈ available D π i σ then D.score i j / denom D π σ i else 0,?_,?_,?_⟩
  · intro j; dsimp only; split
    · exact div_nonneg (score_nn D i j) (denom_pos D π hs i).le
    · exact le_rfl
  · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv,←sum_mul]
    exact (mul_inv_cancel₀ (denom_pos D π hs i).ne').le
  · intro τ hτ
    have he := (hist_eq _ _ _).mp (mem_filter.mp hτ).2
    have avail (ρ : Order n) : available D π i ρ =
        univ \ (prior (ordRank π) i).image ρ := by
      ext j
      rw [mem_available,mem_sdiff,mem_image]
      have hiff : (∃ u ∈ prior (ordRank π) i, ρ u = j) ↔ π (ρ.symm j) < π i := by
        constructor
        · rintro ⟨u,hu,rfl⟩
          rw [symm_apply_apply]
          exact (in_prior (ordRank π) i u).mp hu
        · intro h; exact ⟨ρ.symm j,(in_prior (ordRank π) i (ρ.symm j)).mpr h,apply_symm_apply _ _⟩
      rw [hiff]
      simp [used,hi]
    have h : available D π i τ = available D π i σ := by
      rw [avail,avail,image_congr he]
    have he' : denom D π τ i = denom D π σ i := by unfold denom; rw [h]
    have hj : τ i ∈ available D π i σ := h ▸ own D π τ i
    simp only [ref,he',hj,↓reduceIte]

theorem row_comparison (D : Table a x n) {i : Fin n} (hi : i ∈ D.M) {c : ℝ}
    (hb : balanced a x c) :
    ∑ σ ∈ feasible D.A, weight D.A σ * (log (D.A i (σ i)) - c) ≤
      ∑ σ ∈ feasible D.A, weight D.A σ * avg (fun π => log (regular D.A π σ i)) := by
  have step (π : Order n) :
      ∑ σ ∈ live D, weight D.A σ * (log (ref D π σ i) - log (regular D.A π σ i)) ≤ 0 := by
    calc
      _ ≤ ∑ σ ∈ live D, weight D.A σ * (ref D π σ i / regular D.A π σ i - 1) := by
        apply sum_le_sum
        intro σ hs
        have hp := ref_pos D π hs i
        have hr : 0 < regular D.A π σ i := chance_pos _ _ (live_weight D) _ hs _
        apply mul_le_mul_of_nonneg_left _ (live_weight D σ hs).le
        rw [←log_div hp.ne' hr.ne']
        exact log_le_sub_one_of_pos (div_pos hp hr)
      _ ≤ 0 := by
        simp only [mul_sub,mul_one,sum_sub_distrib,sum_live]
        exact sub_nonpos.mpr (all_bound D π hi)
  have h := avg_le (g:=fun _ => 0) step
  rw [avg_const,avg_sum] at h
  simp only [avg_mul,avg_sub,mul_sub,sum_sub_distrib] at h
  refine le_trans ?_ (sub_nonpos.mp h)
  refine le_of_eq (sum_congr rfl ?_)
  intro σ hs
  rw [ref_avg D hb hs]
  simp [base,hi]

theorem nguyen_pos {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (he : (active b).Nonempty) :
    0 < nguyen b := by
  obtain ⟨a,ha,hp,_⟩ := strip hb
  have hn : Nonempty (Fin (active b).card) := ⟨⟨0,card_pos.mpr he⟩⟩
  rw [nguyen_pad ha hp]
  exact exp_pos _

theorem any_row (A : Mat n) (ha : ∀ i j, 0 ≤ A i j) (i : Fin n)
    (he : (active (A i)).Nonempty) :
    ∑ σ ∈ feasible A, weight A σ * (log (A i (σ i)) - log (nguyen (A i))) ≤
      ∑ σ ∈ feasible A, weight A σ * avg (fun π => log (regular A π σ i)) := by
  obtain ⟨a,ha',hp,_⟩ := strip (ha i)
  have hn : Nonempty (Fin (active (A i)).card) := ⟨⟨0,card_pos.mpr he⟩⟩
  obtain ⟨y,c,h⟩ := balance (fun j => log (a j))
  have hb : balanced a y c := h
  rw [nguyen_pad ha' hp,balanced_R hb,log_exp]
  obtain ⟨D,hd,hm⟩ := make_table a y ha' A ha
  have hr := row_comparison D ((hm i).mpr hp) hb
  rw [hd] at hr
  exact hr

end Best
