module
public import Mixed.Coefficient
public import Mixed.Concavity

@[expose] public section
noncomputable section
namespace Mixed
open Matrix Real Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem bregman (A : I → Sq I) (r : I → ℕ) (hr : ∀ i, 1 ≤ r i)
    (hp : ∀ i, (A i).PosSemidef) (hq : ∀ i, (1 - A i).PosSemidef)
    (ht : ∀ i, (A i).trace ≤ r i) :
    mixed A ≤ ∏ i, ((r i).factorial : ℝ) ^ (1 / (r i : ℝ)) := by
  rw [mixed_eq]
  apply (trace_bound A (fun i => ⟨hp i,hq i⟩) r hr ht).2.trans_eq
  rw [exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [rpow_def_of_pos (by exact_mod_cast Nat.factorial_pos _),g,
    ite_eq_right (by have := hr i; omega)]
  congr 1
  ring

theorem capped (A : I → Sq I) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (hA : ∀ i, Contract (c i • A i)) (ht : ∀ i, (A i).trace ≤ 1)
    (r : I → ℕ) (hr : ∀ i, c i ≤ r i) :
    mixed A ≤ exp (∑ i, (g (r i) - log (c i))) := by
  have hp (i : I) : 1 ≤ r i := by
    have : 0 < r i := by exact_mod_cast (hc i).trans_le (hr i)
    omega
  have he (i : I) : (c i • A i).trace ≤ r i := by
    rw [trace_smul,smul_eq_mul]
    exact (mul_le_of_le_one_right (hc i).le (ht i)).trans (hr i)
  have hx := (trace_bound _ hA r hp he).2
  rw [disc_scale] at hx
  rw [mixed_eq,Finset.sum_sub_distrib,exp_sub,exp_sum _ (fun i => log (c i))]
  simp_rw [exp_log (hc _)]
  rw [le_div_iff₀' (Finset.prod_pos fun i _ => hc i)]
  exact hx

theorem normalized_cap (A : I → Sq I) (r : I → ℕ) (hr : ∀ i, 1 ≤ r i)
    (hp : ∀ i, (A i).PosSemidef) (hq : ∀ i, (1 - (r i:ℝ) • A i).PosSemidef)
    (ht : ∀ i, (A i).trace ≤ 1) :
    mixed A ≤ ∏ i, (((r i).factorial : ℝ) ^ (1 / (r i : ℝ)) / r i) := by
  have h (i) : 0 < (r i : ℝ) := by exact_mod_cast hr i
  apply (capped A (fun i => (r i:ℝ)) h
    (fun i => ⟨(hp i).smul (h i).le,hq i⟩) ht r (fun i => le_rfl)).trans_eq
  rw [exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [exp_sub,exp_log (h i),rpow_def_of_pos (by exact_mod_cast Nat.factorial_pos _),
    g,ite_eq_right (by have := hr i; omega),one_div,div_eq_mul_inv (log _)]

theorem rate {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) :
    n * (g ⌈(n:ℝ)/α⌉₊ - log (n/α)) ≤ -(n:ℝ) + α * (2 + log n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < α := by linarith
  let c := (n:ℝ)/α
  let r := ⌈c⌉₊
  have hc : 0 < c := by unfold c; positivity
  have hcr : c ≤ r := Nat.le_ceil _
  have hrc : (r:ℝ) < c + 1 := Nat.ceil_lt_add_one hc.le
  have hr : (0:ℝ) < r := hc.trans_le hcr
  have hnr : 1 ≤ r := by exact_mod_cast hr
  have hrn : (r:ℝ) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr (show c ≤ (n:ℝ) from div_le_self hn'.le hα))
  have hm : c * (log r - log c) ≤ 1 := by
    have := (le_div_iff₀' hc).mp (log_ratio hr hc)
    linarith
  have hh : c * (g r - log r + 1) ≤ 1 + log n := by
    by_cases h : 0 ≤ g r - log r + 1
    · linarith [mul_le_mul_of_nonneg_right hcr h,upper_fac r hnr,log_le_log hr hrn]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_ge h),log_natCast_nonneg n]
  have hi : c * (g r - log c) ≤ -c + (2 + log n) := by linarith
  have he : α*c = n := by unfold c; field_simp
  have hf := mul_le_mul_of_nonneg_left hi ha.le
  rw [← mul_assoc,mul_add α (-c),mul_neg,he] at hf
  exact hf

end Mixed
