module
public import Best.Table

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ} {a x : Fin k → ℝ} (D : Table a x n)

def base (c : ℝ) (i : Fin n) := if i ∈ D.M then c else log (∑ j, D.A i j)

def owner (σ : Order n) (i : Fin n) (t : Fin k) := σ.symm (D.slot i t)

theorem owner_inj (σ : Order n) {i : Fin n} (hi : i ∈ D.M) :
    Function.Injective (owner D σ i) := σ.symm.injective.comp (D.inj i hi)

theorem denom_mark (π σ : Order n) {i : Fin n} (hi : i ∈ D.M) :
    denom D π σ i = ∑ t : Fin k with π i ≤ π (owner D σ i t), exp (x t) := by
  let s := univ.filter (fun t => π i ≤ π (owner D σ i t))
  have hs : s.image (D.slot i) ⊆ available D π i σ := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact (mem_available D π σ i _).mpr (fun h => h.2.not_ge (mem_filter.mp ht).2)
  have he : ∑ j ∈ s.image (D.slot i), D.score i j = denom D π σ i := by
    refine sum_subset hs ?_
    intro j hj hno
    apply D.outside i hi
    by_contra hn
    obtain ⟨t,rfl⟩ := D.cover i hi j (lt_of_le_of_ne (D.nn i j) (Ne.symm hn))
    exact hno (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,le_of_not_gt
      (fun hl => (mem_available D π σ i _).mp hj ⟨hi,hl⟩)⟩,rfl⟩)
  rw [←he,sum_image (D.inj i hi).injOn]
  exact sum_congr rfl fun t _ => D.val i hi t

theorem ref_avg {c : ℝ} (hb : balanced a x c) {σ : Order n} (hσ : σ ∈ live D)
    (i : Fin n) :
    avg (fun π => log (ref D π σ i)) = log (D.A i (σ i)) - base D c i := by
  have he (π : Order n) : log (ref D π σ i) = log (D.score i (σ i)) - log (denom D π σ i) :=
    log_div (score_pos D ((live_iff D σ).mp hσ i)).ne' (denom_pos D π hσ i).ne'
  simp_rw [he]
  rw [avg_sub,avg_const]
  by_cases hi : i ∈ D.M
  · obtain ⟨t,ht⟩ := D.cover i hi _ ((live_iff D σ).mp hσ i)
    have hf : owner D σ i t = i := by simp [owner,ht]
    have h := avg_term (owner_inj D σ hi) x t
    rw [hf] at h
    simp_rw [denom_mark D _ _ hi]
    rw [h,←ht,D.ent i hi,D.val i hi,log_exp]
    simp only [base,hi,↓reduceIte]
    linarith [hb t]
  · have h (π : Order n) : available D π i σ = univ := by
      ext j; simp [used,hi]
    simp only [denom,h,D.plain i hi,avg_const,base,hi,↓reduceIte]

def cost (u v : ℝ) := v/u - 1 - log (v/u)

theorem cost_nn {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ cost u v :=
  sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hv hu))

theorem cost_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) : 0 < cost u v :=
  sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hv hu) (fun e => hne
    ((div_eq_one_iff_eq hu.ne').mp e).symm))

def gap (π σ : Order n) (i : Fin n) := cost (act D π σ i) (ref D π σ i)

theorem gap_nn (π : Order n) {σ : Order n} (hσ : σ ∈ live D) (i : Fin n) :
    0 ≤ gap D π σ i := cost_nn (act_pos D π hσ i) (ref_pos D π hσ i)

theorem entropy_budget {c : ℝ} (hb : balanced a x c) {σ : Order n} (hσ : σ ∈ live D) :
    ∑ i, avg (fun π => gap D π σ i) =
      (∑ i, base D c i) - log (perm D.A) +
        ∑ i, (avg (fun π => ref D π σ i / act D π σ i) - 1) := by
  have hs (π : Order n) : ∑ i, log (act D π σ i) = log (weight D.A σ) - log (perm D.A) := by
    rw [←sum_live D]
    exact chain _ _ (live_weight D) (rank D π) (rank_inj D π) hσ
  have hl (i : Fin n) (π : Order n) : gap D π σ i =
      (ref D π σ i / act D π σ i - 1) - (log (ref D π σ i) - log (act D π σ i)) := by
    unfold gap cost
    rw [log_div (ref_pos D π hσ i).ne' (act_pos D π hσ i).ne']
  have hact : (∑ i, avg (fun π => log (act D π σ i))) =
      log (weight D.A σ) - log (perm D.A) := by
    rw [← avg_sum univ (fun π i => log (act D π σ i))]
    simp_rw [hs,avg_const]
  have hw : log (weight D.A σ) = ∑ i, log (D.A i (σ i)) :=
    log_prod fun i _ => ((live_iff D σ).mp hσ i).ne'
  simp only [hl,avg_sub,avg_const,ref_avg D hb hσ,sum_sub_distrib]
  rw [hact,hw]
  ring

theorem universal {c z : ℝ} (hb : balanced a x c) (hn : (live D).Nonempty)
    (hgap : ∀ σ ∈ live D, z ≤ ∑ i, avg (fun π => gap D π σ i)) :
    log (perm D.A) ≤ ∑ i, base D c i - z := by
  have hp : 0 < perm D.A := by rw [←sum_live D]; exact sum_pos (live_weight D) hn
  have hi (i : Fin n) :
      ∑ σ ∈ live D, weight D.A σ * (avg (fun π => ref D π σ i / act D π σ i) - 1) ≤ 0 := by
    have hh := avg_le (g:=fun _ => perm D.A) (fun π => ref_bound D π i)
    rw [avg_const,avg_sum] at hh
    simp only [avg_mul] at hh
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_live]
    exact sub_nonpos.mpr hh
  have hu : ∑ σ ∈ live D, weight D.A σ * z = perm D.A * z := by rw [←sum_mul,sum_live]
  have he : (∑ σ ∈ live D, weight D.A σ *
      ((∑ i, base D c i) - log (perm D.A) + ∑ i, (avg (fun π => ref D π σ i / act D π σ i) - 1))) ≤
      perm D.A * ((∑ i, base D c i) - log (perm D.A)) := by
    simp only [mul_add,sum_add_distrib]
    rw [←sum_mul,sum_live]
    apply add_le_of_nonpos_right
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun i _ => hi i
  have hh : perm D.A * z ≤ perm D.A * ((∑ i, base D c i) - log (perm D.A)) := by
    rw [←hu]
    exact (sum_le_sum (fun σ h => mul_le_mul_of_nonneg_left
      ((hgap σ h).trans_eq (entropy_budget D hb h)) (live_weight D σ h).le)).trans he
  linarith [(mul_le_mul_iff_right₀ hp).mp hh]
end Best
