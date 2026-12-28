module

public import R.Scalar

@[expose] public section
noncomputable section
namespace Ratios

abbrev Word (d : ℕ) := Fin d → Bool
abbrev Ker (ι : Type) := ι → ι → ℝ
abbrev headBit {d : ℕ} (b : Bool) (x : Word d) : Word (d+1) :=
  @Fin.cons d (fun _ => Bool) b x

def avg : (d : ℕ) → (Word d → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | d+1, f => (avg d (f ∘ headBit false) + avg d (f ∘ headBit true)) / 2

def noise (r : ℝ) : (d : ℕ) → Ker (Word d) → ℝ
  | 0, f => f (fun _ => false) (fun _ => false)
  | d+1, f =>
    ((1+r) * (noise r d (fun x y => f (headBit false x) (headBit false y)) +
              noise r d (fun x y => f (headBit true x) (headBit true y))) +
     (1-r) * (noise r d (fun x y => f (headBit false x) (headBit true y)) +
              noise r d (fun x y => f (headBit true x) (headBit false y)))) / 4

theorem noise_add (r : ℝ) (d : ℕ) (f g : Ker (Word d)) :
    noise r d (fun x y => f x y + g x y) = noise r d f + noise r d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [noise]
    conv_lhs =>
      arg 1
      arg 1
      arg 2
      arg 1
      rw [ih (fun x y => f (headBit false x) (headBit false y))
        (fun x y => g (headBit false x) (headBit false y))]
    rw [ih (fun x y => f (headBit true x) (headBit true y))
      (fun x y => g (headBit true x) (headBit true y)),
      ih (fun x y => f (headBit false x) (headBit true y))
      (fun x y => g (headBit false x) (headBit true y)),
      ih (fun x y => f (headBit true x) (headBit false y))
      (fun x y => g (headBit true x) (headBit false y))]
    ring

theorem noise_mul (r c : ℝ) (d : ℕ) (f : Ker (Word d)) :
    noise r d (fun x y => c * f x y) = c * noise r d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [noise, ih]
    ring

theorem noise_const (r c : ℝ) (d : ℕ) : noise r d (fun _ _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih => rw [noise, ih]; ring

theorem noise_mono {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) {d : ℕ}
    {f g : Ker (Word d)} (h : ∀ x y, f x y ≤ g x y) :
    noise r d f ≤ noise r d g := by
  induction d with
  | zero => exact h _ _
  | succ d ih =>
    rw [noise, noise]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (ih fun _ _ => h _ _) (ih fun _ _ => h _ _)) (by linarith))
      (mul_le_mul_of_nonneg_left (add_le_add
      (ih fun _ _ => h _ _) (ih fun _ _ => h _ _)) (by linarith))

theorem noise_ind (d : ℕ) (f g : Word d → ℝ) :
    noise 0 d (fun x y => f x * g y) = avg d f * avg d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [avg, avg, noise]
    simp only [Function.comp_def]
    rw [ih (fun x => f (headBit false x)) (fun y => g (headBit false y)),
        ih (fun x => f (headBit true x)) (fun y => g (headBit true y)),
        ih (fun x => f (headBit false x)) (fun y => g (headBit true y)),
        ih (fun x => f (headBit true x)) (fun y => g (headBit false y))]
    ring

theorem avg_const (c : ℝ) (d : ℕ) : avg d (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [avg,Function.comp_def,ih]; ring

theorem avg_as_noise (d : ℕ) (f : Word d → ℝ) :
    avg d f = noise 0 d (fun x _ => f x) := by
  simpa [avg_const] using (noise_ind d f (fun _ => 1)).symm

def channel (r : ℝ) (d : ℕ) : Ker (Word d) →ₗ[ℝ] ℝ where
  toFun := noise r d
  map_add' := noise_add r d
  map_smul' c f := noise_mul r c d f

theorem collision (d : ℕ) :
    noise 0 d (fun x y => if x = y then 1 else 0) = ((2:ℝ)^d)⁻¹ := by
  induction d with
  | zero => simp [noise]
  | succ d ih =>
    rw [noise]
    simp only [headBit, Fin.cons_inj, true_and, Bool.false_eq_true, Bool.true_eq_false,
      false_and, ite_false, ih, noise_const]
    rw [pow_succ, mul_inv_rev]
    ring
