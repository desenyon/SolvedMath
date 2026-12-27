module
public import R.Null
@[expose] public section
noncomputable section
namespace Plane

structure Shape (f : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ f i
  minor : ∀ i j : ℕ, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

def addFactor (b c : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  b*f i + c*i*f (i-1)

variable {f : ℕ → ℝ}

theorem cross (h : Shape f) {i j : ℕ} (lt : i < j) :
    ((j:ℝ)+1)*f i*f j + (i:ℝ)*f (i-1)*f (j+1) ≤
      ((i:ℝ)+1)*f i*f j + (j:ℝ)*f (i+1)*f (j-1) := by
  have a := h.minor i (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at a
  have b : (i:ℝ)*f (i-1)*f (j+1) ≤ (i:ℝ)*f i*f j := by
    by_cases hi : i = 0
    · simp [hi]
    have u := h.minor (i-1) j (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at u
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) i)
  linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

theorem square_part (h : Shape f) {i j : ℕ} (lt : i < j) :
    (i:ℝ)*(j+1:ℝ)*f (i-1)*f j ≤ (i+1:ℝ)*j*f i*f (j-1) := by
  by_cases hi : i = 0
  · have := h.pos 0
    have := h.pos (j-1)
    simp only [hi,Nat.cast_zero,zero_mul]
    positivity
  have u := h.minor (i-1) (j-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.sub_add_cancel (by omega : 1 ≤ j)] at u
  have a : (i:ℝ)*(j+1:ℝ) ≤ (i+1:ℝ)*j := by
    linarith [show (i:ℝ) ≤ j by exact_mod_cast lt.le]
  linarith only [mul_le_mul a u (mul_nonneg (h.pos _) (h.pos _)) (by positivity)]

theorem Shape.step (h : Shape f) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Shape (addFactor b c f) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg hb (h.pos _)) (mul_nonneg (mul_nonneg hc (by positivity)) (h.pos _))
  intro i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_of_eq (mul_comm _ _)
  simp only [addFactor,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (h.minor i j lt.le) (sq_nonneg b),
    mul_le_mul_of_nonneg_left (cross h lt) (mul_nonneg hb hc),
    mul_le_mul_of_nonneg_left (square_part h lt) (sq_nonneg c)]

theorem shape_one : Shape (fun i => if i=0 then 1 else 0) := by
  constructor
  · intro i
    split <;> norm_num
  intro i j _
  simp
end Plane
