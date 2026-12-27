module
public import M.Account

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Real
variable {I : Type} [Fintype I] [LinearOrder I]

def entropy2 (m : ℝ) := -xl m - xl (1-m)
def bound3 (m p : ℝ) := entropy2 m + tri (1-m) p (m-p)

theorem scaled_log {a b m r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a → 0 < b)
    (hm : 0 < m) (hr : 0 < r) :
    a * log b - xl a ≤ b*m/r-a + a * (log r - log m) := by
  rcases ha.eq_or_lt with e|h
  · rw [←e,xl]; simp only [zero_mul,sub_zero,add_zero]; positivity
  have h' := log_score ha (div_nonneg (mul_nonneg hb hm.le) hr.le)
    (fun u => div_pos (mul_pos (hp u) hm) hr)
  rw [log_div (mul_pos (hp h) hm).ne' hr.ne',log_mul (hp h).ne' hm.ne'] at h'
  unfold xl; linarith

theorem row_bound {a b : I → ℝ} (i : I)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hp : ∀ j, 0 < a j → 0 < b j)
    (ht : ∑ j, a j = 1) (hd : b i = 1)
    {m r : ℝ} (em : m = 1-a i) (hm : 0 < m)
    (er : ∑ j ∈ univ.erase i, b j = r) (hr : 0 < r) :
    (∑ j, a j * log (b j)) - (∑ j, xl (a j)) ≤ m * log r + entropy2 m := by
  have hs : ∑ j ∈ univ.erase i, a j = m := by rw [sum_erase_eq_sub (mem_univ i),ht,←em]
  have e := sum_le_sum (s:=univ.erase i) (fun j _ => scaled_log (ha j) (hb j) (hp j) hm hr)
  rw [sum_add_distrib,sum_sub_distrib (f:=fun j => b j*m/r),←sum_mul,←sum_div,
    ←sum_mul,hs,er,mul_div_cancel_left₀ _ hr.ne'] at e
  rw [←sum_sub_distrib,←add_sum_erase univ _ (mem_univ i),hd,log_one,mul_zero]
  unfold entropy2
  rw [show 1-m = a i by linarith,show xl m=m*log m from rfl]
  linarith

namespace Law
variable (L : Law I)

structure Weighted (X : I → I → ℝ) (D : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ X i j
  diag : ∀ i, X i i = 1
  pos : 0 < D
  prob : ∀ σ : Perm I, L.w σ = (∏ i, X i (σ i)) / D

namespace Weighted
variable {L} {X : I → I → ℝ} {D : ℝ} (W : L.Weighted X D)
include W

theorem pos_factor (σ : Perm I) (h : 0 < L.w σ) (i : I) : 0 < X i (σ i) := by
  by_contra! hn
  have hz := le_antisymm hn (W.nn _ _)
  have he := W.prob σ
  rw [prod_eq_zero (mem_univ i) hz,zero_div] at he
  exact h.ne' he

theorem support (i j : I) (h : 0 < L.p i j) : 0 < X i j := by
  by_contra! hn
  have he : L.p i j = 0 := by
    apply sum_eq_zero
    intro σ _
    by_cases e : σ i = j
    · have hz : L.w σ = 0 := le_antisymm
        (le_of_not_gt fun ht => hn.not_gt (e ▸ W.pos_factor σ ht i)) (L.nn σ)
      rw [hz,zero_mul]
    · simp [e]
  exact h.ne' he

theorem log_partition :
    L.avg (fun σ => log (L.w σ)) =
    (∑ i, ∑ j, L.p i j * log (X i j)) - log D := by
  have he : L.avg (fun σ => log (L.w σ)) =
      L.avg (fun σ => (∑ i, log (X i (σ i))) - log D) := by
    apply sum_congr rfl
    intro σ _
    rcases (L.nn σ).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    have ef := W.pos_factor σ h
    have eh : log (L.w σ) = (∑ i, log (X i (σ i))) - log D := by
      rw [W.prob,log_div (prod_pos (fun i _ => ef i)).ne' W.pos.ne',
        log_prod (fun i _ => (ef i).ne')]
    exact congrArg (L.w σ * ·) eh
  rw [he,L.avg_sub,L.avg_const,L.avg_sum]
  exact congrArg (· - log D) (sum_congr rfl fun i _ => L.marginal i (fun j => log (X i j)))

end Weighted
end Law
end Modulus
