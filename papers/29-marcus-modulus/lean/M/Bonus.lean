module
public import M.Signal

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

theorem triggered_pay {v : I → ℝ} (hn : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1)
    {i b x y : I} (bi : b ≠ i) (xy : x ≠ y) {σ : Perm I} (hp : 0 < v (σ i))
    (hx : v x < 1) :
    ((6/7)*(1-v x-v y)/(1-v x)) * (if σ b = x ∧ σ i = y then 1 else 0) / 6 ≤
    mean fun τ => (6/7)*triggered i b x y v σ τ / stock v τ σ i := by
  have hx' := sub_pos.mpr hx
  by_cases h : σ b = x ∧ σ i = y
  · rw [ite_eq_left h,mul_one]
    have e : (6/7)*(1-v x-v y)/(1-v x)/6 = ((6/7)/(1-v x))*((1-v x-v y)/6) := by ring
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_left
      (triggered_average hn ht bi xy h.1 h.2) (by positivity))
    rw [←mean_mul]
    apply mean_mono
    intro τ
    by_cases a : τ b < τ i
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (triggered_nn hn _ _ _ _ _ _))
        (stock_pos hn τ σ i hp) (stock_cap hn ht a h.1)
    · simp [triggered,signal,a]
  · rw [ite_eq_right h,mul_zero,zero_div,←mean_const (I:=Perm I) 0]
    apply mean_mono
    intro τ
    exact div_nonneg (mul_nonneg (by norm_num) (triggered_nn hn _ _ _ _ _ _))
      (stock_pos hn τ σ i hp).le

def value (u v t p : ℝ) := ((6/7)*(1-u-v)/(1-u)*t - 2*(p-t))/6

theorem signal_point {v : I → ℝ} (hn : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1)
    {i b x y : I} (bi : b ≠ i) (xy : x ≠ y) (hx : v x < 1)
    {σ : Perm I} (hp : 0 < v (σ i)) :
    value (v x) (v y) (if σ b = x ∧ σ i = y then 1 else 0) (if σ b = x then 1 else 0) ≤
    mean fun τ => gain v τ σ i (signal i b x y τ σ) := by
  unfold gain
  rw [mean_sub,mean_mul 2,signal_cost bi xy]
  have e : (if σ b = x ∧ σ i ≠ y then (1:ℝ) else 0) =
      (if σ b = x then 1 else 0) - (if σ b = x ∧ σ i = y then 1 else 0) := by
    by_cases h : σ b = x <;> by_cases f : σ i = y <;> simp [h,f]
  rw [e,value,sub_div,mul_div_assoc 2]
  exact sub_le_sub (triggered_pay hn ht bi xy hp hx) le_rfl

namespace Law
variable (L : Law I)

def pair (b i x y : I) := L.avg fun σ => if σ b = x ∧ σ i = y then 1 else 0

def bonus (i b x y : I) :=
  L.avg fun σ => mean fun τ => gain (L.p i) τ σ i (signal i b x y τ σ)

theorem bonus_bound {i b x y : I} (bi : b ≠ i) (xy : x ≠ y) (hx : L.p i x < 1) :
    value (L.p i x) (L.p i y) (L.pair b i x y) (L.p b x) ≤ L.bonus i b x y := by
  let h := fun σ : Perm I => if σ b = x ∧ σ i = y then (1:ℝ) else 0
  let k := fun σ : Perm I => if σ b = x then (1:ℝ) else 0
  have e : value (L.p i x) (L.p i y) (L.pair b i x y) (L.p b x) =
      L.avg fun σ => value (L.p i x) (L.p i y) (h σ) (k σ) := by
    change value _ _ (L.avg h) (L.avg k) = _
    simp only [value,div_eq_inv_mul,avg_mul,avg_sub]
  rw [e,bonus]
  apply sum_le_sum
  intro σ _
  rcases (L.nn σ).eq_or_lt with he|hs
  · rw [←he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (signal_point (L.p_nn i) (L.p_sum i) bi xy hx (L.p_pos σ hs i)) hs.le

end Law
end Modulus
