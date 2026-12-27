module
public import M.Step

@[expose] public section
noncomputable section
namespace Remainder
open Real
variable [Start] {n l s v w a b : ℕ}

def charge (p : ℕ) : ℝ := if p = 0 then 1 else exp ((first:ℝ)/8)
def pairCost (v w : ℕ) := fac v * fac (w+1) * charge (v+w)
def billRatio (n v w : ℕ) := fac (n-(v+w)) * pairCost v w

theorem pairPos (v w : ℕ) : 0 ≤ pairCost v w := by
  unfold pairCost fac charge
  split <;> positivity

theorem onset (hs : first ≤ s) {p : ℕ} (hp : s ≤ 2*p) :
    ((↑(s+1) : ℝ)^p) * exp ((first:ℝ)/8) ≤ (capAt s:ℝ)^p := by
  have a : (↑(s+1):ℝ) ≤ exp (-(1/4)) * (capAt s:ℝ) := by
    have t : 4*(s+1:ℝ) ≤ 3*(capAt s:ℝ) := by
      exact_mod_cast (show 4*(s+1) ≤ 3*capAt s by have := cap_low hs; have := first_lb; omega)
    have f := mul_le_mul_of_nonneg_right (add_one_le_exp (-(1/4))) (Nat.cast_nonneg (α:=ℝ) (capAt s))
    push_cast
    linarith
  have b : (first:ℝ) ≤ 2*p := by exact_mod_cast (hs.trans hp)
  have c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a p)
    (exp_pos ((first:ℝ)/8)).le
  apply c.trans
  rw [mul_pow,←exp_nat_mul,mul_right_comm,←exp_add]
  exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))

omit [Start] in
theorem pair_up {t : ℕ} (hv : a+v ≤ t) (hw : b+w+1 ≤ t) :
    fac (a+v) * fac (b+w+1) ≤ fac a * fac (b+1) * (t:ℝ)^(v+w) := by
  rw [pow_add,mul_mul_mul_comm (fac a),show b+w+1 = b+1+w by omega]
  exact mul_le_mul (up hv) (up (by omega)) (fac_nn _) (mul_nonneg (fac_nn _) (by positivity))

theorem pair_step (hs : first ≤ s) (hm : v+w ≤ s)
    (hv : v+w = 0 ∨ s ≤ 2*v+w) (ht : a+b+(v+w) ≤ tri s) :
    pairCost (a+v) (b+w) ≤ pairCost a b * (capAt s:ℝ)^(v+w) := by
  by_cases hz : v+w = 0
  · simp [show v=0 by omega,show w=0 by omega]
  have hp : a+v+(b+w) ≠ 0 := by omega
  unfold pairCost
  rw [charge,ite_eq_right hp]
  by_cases ha : a+b = 0
  · rw [charge,ite_eq_left ha,mul_one]
    refine (mul_le_mul_of_nonneg_right (pair_up (a:=a) (b:=b) (v:=v) (w:=w)
      (t:=s+1) (by omega) (by omega)) (exp_pos _).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (onset hs (by omega)) (mul_nonneg (fac_nn _) (fac_nn _))
  · rw [charge,ite_eq_right ha,mul_right_comm (fac a * fac (b+1))]
    have := first_lb
    exact mul_le_mul_of_nonneg_right (pair_up (by unfold capAt; omega)
      (by unfold capAt; omega)) (exp_pos _).le

theorem bill_step (h : Scale n l) (hs : first ≤ s) (sl : s ≤ l)
    (hm : v+w ≤ s) (hv : v+w = 0 ∨ s ≤ 2*v+w) (ht : a+b+(v+w) ≤ tri s) :
    billRatio n (a+v) (b+w) * (height n l s ^ w)^2 ≤
      billRatio n a b * (slice l s v w)^2 := by
  have tn : tri s ≤ n := by
    have := h.lo
    have := Nat.pow_le_pow_left sl 2
    have := tri_le s
    omega
  have u := pair_step hs hm hv ht
  have d := down ht tn
  have k := slice_sq h hs sl hv
  let z := n-(a+b+(v+w))
  calc
    _ = fac z * pairCost (a+v) (b+w) * (height n l s ^ w)^2 := by
      unfold billRatio z
      rw [show a+v+(b+w) = a+b+(v+w) by omega]
    _ ≤ fac z * (pairCost a b * (capAt s:ℝ)^(v+w)) *
        (height n l s ^ w)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u (fac_nn _)) (sq_nonneg _)
    _ = (fac z * pairCost a b) * ((capAt s:ℝ)^(v+w)*(height n l s ^ w)^2) := by ring
    _ ≤ (fac z * pairCost a b) * ((↑(n - tri s):ℝ)^(v+w)*(slice l s v w)^2) :=
      mul_le_mul_of_nonneg_left k (mul_nonneg (fac_nn _) (pairPos _ _))
    _ = fac z * (↑(n - tri s):ℝ)^(v+w) * pairCost a b * (slice l s v w)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (pairPos _ _)) (sq_nonneg _)

end Remainder
