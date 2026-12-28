module
public import R.Noise
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
noncomputable section
namespace Ratios
variable {d : ℕ} {r : ℝ}

def bil (r : ℝ) (f g : Word d → ℝ) := noise r d (fun x y => f x * g y)

theorem bil_cons (r : ℝ) (f g : Word (d+1) → ℝ) :
    bil r f g =
    ((1+r) * (bil r (f ∘ headBit false) (g ∘ headBit false) +
              bil r (f ∘ headBit true) (g ∘ headBit true)) +
     (1-r) * (bil r (f ∘ headBit false) (g ∘ headBit true) +
              bil r (f ∘ headBit true) (g ∘ headBit false))) / 4 := by
  unfold bil; rw [noise]; rfl

theorem bil_quad (r t : ℝ) (f g : Word d → ℝ) :
    bil r (fun i => t*f i + g i) (fun i => t*f i + g i) =
      bil r f f * (t*t) + (bil r f g + bil r g f) * t + bil r g g := by
  have e (x y : Word d) : (t*f x + g x) * (t*f y + g y) =
      (t*t)*(f x*f y) + t*(f x*g y+g x*f y) + g x*g y := by ring
  unfold bil
  simp only [e, noise_add, noise_mul]
  ring

theorem bil_nonneg (hr : 0 ≤ r) (f : Word d → ℝ) : 0 ≤ bil r f f := by
  induction d with
  | zero => exact mul_self_nonneg _
  | succ d ih =>
    let a := f ∘ headBit false
    let b := f ∘ headBit true
    have hl := ih (fun i => (1:ℝ)*a i + b i)
    have ht := ih (fun i => (-1:ℝ)*a i + b i)
    rw [bil_quad] at hl ht
    rw [bil_cons]
    dsimp [a,b] at hl ht
    linarith only [hl, mul_nonneg hr ht]

def Binary {ι : Type} (f : ι → ℝ) := ∀ i, f i = 0 ∨ f i = 1

theorem avg_range {f : Word d → ℝ} (hf : Binary f) : 0 ≤ avg d f ∧ avg d f ≤ 1 := by
  rw [avg_as_noise]
  constructor
  · conv_lhs => rw [← noise_const 0 0 d]
    exact noise_mono le_rfl zero_le_one fun x _ => by rcases hf x with e|e <;> simp [e]
  · rw [← noise_const 0 1 d]
    exact noise_mono le_rfl zero_le_one fun x _ => by rcases hf x with e|e <;> simp [e]

theorem stability (hr : 0 ≤ r) (hl : r < 1) {f : Word d → ℝ} (hf : Binary f) :
    bil r f f ≤ (avg d f) ^ (1 + gain r) := by
  induction d with
  | zero =>
    have hp : 0 < gain r := by unfold gain; linarith
    simp only [bil, noise, avg]
    rcases hf (fun _ => false) with e|e <;> simp [e,pow_sep (show (0:ℝ) ≤ 0 by simp) hp]
  | succ d ih =>
    let a := f ∘ headBit false
    let b := f ∘ headBit true
    have ha : Binary a := fun i => hf _
    have hb : Binary b := fun i => hf _
    have hl₁ := ih ha
    have hl₂ := ih hb
    have hc := discrim_le_zero (a := bil r a a) (b := bil r a b + bil r b a)
      (c := bil r b b) (fun x => by rw [← bil_quad]; exact bil_nonneg hr _)
    unfold discrim at hc
    have hq : ((bil r a b + bil r b a)/2)^2 ≤
        (avg d a)^(1+gain r) * (avg d b)^(1+gain r) := by
      refine le_trans ?_ (mul_le_mul hl₁ hl₂ (bil_nonneg hr b)
        ((bil_nonneg hr a).trans hl₁))
      linarith
    have e := split_bound (avg_range ha).1 (avg_range hb).1 hr hl hq
    rw [bil_cons, avg]
    change ((1+r) * (bil r a a + bil r b b) +
      (1-r)*(bil r a b+bil r b a))/4 ≤ ((avg d a+avg d b)/2)^(1+gain r)
    linarith only [e, mul_le_mul_of_nonneg_left (add_le_add hl₁ hl₂)
      (by linarith : (0:ℝ) ≤ 1+r)]

def cutoff (r : ℝ) : ℝ := (1/2:ℝ) ^ ((gain r)⁻¹)
def price (r : ℝ) : ℝ := 4 / cutoff r

theorem cutoff_pos (r : ℝ) : 0 < cutoff r := by unfold cutoff; positivity
theorem price_pos (r : ℝ) : 0 < price r := div_pos (by norm_num) (cutoff_pos r)

theorem small_set (hr : 0 ≤ r) (hl : r < 1) {f : Word d → ℝ} (hf : Binary f)
    (g : ℝ) (hg : 0 ≤ g) :
    bil r f f - avg d f / 2 - 2 * g - price r * (avg d f - g)^2 ≤ 0 := by
  let p := avg d f
  have hp : 0 ≤ p := (avg_range hf).1
  have hv : 0 < gain r := by unfold gain; linarith
  have ht := mul_nonneg (price_pos r).le (sq_nonneg (p-g))
  have he : bil r f f ≤ p * p^(gain r) := by
    rw [← pow_sep hp hv]
    exact stability hr hl hf
  change bil r f f - p/2 - 2*g - price r*(p-g)^2 ≤ 0
  by_cases hc : p ≤ cutoff r
  · have h := Real.rpow_le_rpow hp hc hv.le
    rw [cutoff, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),
      inv_mul_cancel₀ hv.ne', Real.rpow_one] at h
    linarith [mul_le_mul_of_nonneg_left h hp]
  have h : p^(gain r) ≤ 1 := (Real.rpow_le_rpow hp (avg_range hf).2 hv.le).trans (by simp)
  have hu : bil r f f ≤ p := by nlinarith
  by_cases hpg : p ≤ 2*g
  · linarith
  have ha : p ≤ price r*(p-g)^2 := by
    rw [price, div_mul_eq_mul_div, le_div_iff₀ (cutoff_pos r)]
    nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hc).le hp,
      mul_nonneg (show 0 ≤ p-2*g by linarith) (show 0 ≤ 3*p-2*g by linarith)]
  linarith
