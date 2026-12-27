module
public import M.Scale

@[expose] public section
noncomputable section
namespace Remainder

variable {n l s v w : ℕ}

def slice (l s v w : ℕ) : ℝ :=
  if v+w = 0 then 1 else side l s ^ (s-w) * axis l s ^ w

theorem slice_nn (hs : 1 ≤ s) (sl : s ≤ l) (v w : ℕ) : 0 ≤ slice l s v w := by
  have := axis_pos hs sl
  have := side_nn l s
  unfold slice
  split <;> positivity

theorem slice_sq (h : Scale n l) (hs : 1 ≤ s) (sl : s ≤ l)
    (hv : v+w = 0 ∨ s ≤ 2*v+w) :
    (tri s:ℝ)^(v+w) * (height n l s ^ w)^2 ≤
      (↑(n - tri s):ℝ)^(v+w) * (slice l s v w)^2 := by
  unfold slice
  split
  next e => simp [show v = 0 by omega,show w = 0 by omega]
  next e =>
    have b : side l s ≤ 1 := by
      unfold side
      linarith [(drop_bounds hs sl).2]
    have r := pow_le_pow_of_le_one (side_nn l s) b (show (s-w)*2 ≤ 4*v by omega)
    calc
      _ = (tri s:ℝ)^v * ((tri s:ℝ) * height n l s ^ 2)^w := by ring
      _ ≤ ((↑(n-tri s):ℝ)*side l s ^ 4)^v *
          ((↑(n-tri s):ℝ)*axis l s ^ 2)^w := by
        rw [height_sq n l hs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (side_fourth h sl) v) (by positivity)
      _ = (↑(n-tri s):ℝ)^(v+w) * (axis l s ^ w)^2 * side l s ^ (4*v) := by ring
      _ ≤ (↑(n-tri s):ℝ)^(v+w) * (axis l s ^ w)^2 * side l s ^ ((s-w)*2) :=
        mul_le_mul_of_nonneg_left r (by positivity)
      _ = _ := by ring

def fac (a : ℕ) : ℝ := a.factorial

theorem fac_nn (a : ℕ) : 0 ≤ fac a := by unfold fac; positivity

theorem up {a b t : ℕ} (ht : a+b ≤ t) : fac (a+b) ≤ fac a * (t:ℝ)^b := by
  unfold fac
  exact_mod_cast (show (a+b).factorial ≤ a.factorial*t^b by
    rw [←Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add a b).trans
      (Nat.pow_le_pow_left ht b)))

theorem down {a b t : ℕ} (ht : a+b ≤ t) (tn : t ≤ n) :
    fac (n-(a+b)) * (↑(n-t):ℝ)^b ≤ fac (n-a) := by
  unfold fac
  have e : n-(a+b)=n-a-b := by omega
  rw [e]
  exact_mod_cast (show (n-a-b).factorial*(n-t)^b ≤ (n-a).factorial by
    refine le_trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
      (show n-t ≤ n-a+1-b by omega) b).trans (Nat.pow_sub_le_descFactorial _ _))) ?_
    exact le_of_eq (Nat.factorial_mul_descFactorial (by omega)))


def ratio (n v w : ℕ) : ℝ := fac (n-(v+w))*fac v*fac w

theorem ratio_nn (n v w : ℕ) : 0 ≤ ratio n v w :=
  mul_nonneg (mul_nonneg (fac_nn _) (fac_nn _)) (fac_nn _)

theorem ratio_step {a b : ℕ} (h : Scale n l) (hs : 1 ≤ s) (sl : s ≤ l)
    (hv : v+w = 0 ∨ s ≤ 2*v+w) (ht : a+b+(v+w) ≤ tri s) :
    ratio n (a+v) (b+w) * (height n l s ^ w)^2 ≤
      ratio n a b * (slice l s v w)^2 := by
  have tn : tri s ≤ n := by
    have := h.lo
    have := Nat.pow_le_pow_left sl 2
    have := tri_le s
    omega
  have u := mul_le_mul (up (show a+v ≤ tri s by omega)) (up (show b+w ≤ tri s by omega))
    (fac_nn _) (mul_nonneg (fac_nn _) (by positivity))
  have d := down ht tn
  have k := slice_sq h hs sl hv
  let z := n-(a+b+(v+w))
  calc
    _ = fac z * (fac (a+v)*fac (b+w)) * (height n l s ^ w)^2 := by
      unfold ratio z
      rw [show a+v+(b+w) = a+b+(v+w) by omega]
      ring
    _ ≤ fac z * (fac a * (tri s:ℝ)^v * (fac b * (tri s:ℝ)^w)) *
        (height n l s ^ w)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u (fac_nn _)) (sq_nonneg _)
    _ = (fac z * fac a * fac b) * ((tri s:ℝ)^(v+w)*(height n l s ^ w)^2) := by ring
    _ ≤ (fac z * fac a * fac b) * ((↑(n - tri s):ℝ)^(v+w)*(slice l s v w)^2) :=
      mul_le_mul_of_nonneg_left k (mul_nonneg (mul_nonneg (fac_nn _) (fac_nn _)) (fac_nn _))
    _ = fac z * (↑(n - tri s):ℝ)^(v+w) * fac a * fac b * (slice l s v w)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right d (fac_nn _)) (fac_nn _)) (sq_nonneg _)

end Remainder
