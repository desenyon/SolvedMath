module
public import E.Near

@[expose] public section
noncomputable section
namespace Expo
open Real
variable {x y v a b t r : ℝ}

def fine (x : ℝ) := 2/x + 100/x^2

theorem fine_pos (p : 0 < x) : 0 < fine x := by unfold fine;positivity

theorem fine_max (hx : 1000 ≤ x) : fine x ≤ 1/2 := by
  have p : 0 < x := by linarith
  unfold fine
  field_simp
  nlinarith

theorem extraction_factor (ha : x*y ≤ a)
    (hu : b ≤ a) {e : ℝ} (he : e ≤ 1) (lo : 1/x^2 ≤ e) :
    (e-1/x^2)*(x*y) ≤ a-(1-e)*b-1/x^2*a := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr lo),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]

theorem fine_factor (hx : 1000 ≤ x) (hy : 0 ≤ y) (uy : y ≤ 1/2) (ha : x*y ≤ a)
    (hb : 0 ≤ b) (hu : b ≤ a) (small : b ≤ 2) :
    2*y ≤ (a-(1-fine x)*b-1/x^2*a)*(1-y) := by
  have p : 0 < x := by linarith
  by_cases z : x*y ≤ 10
  · have w : 1/x^2 ≤ fine x := by unfold fine;field_simp;linarith
    have g := extraction_factor ha hu (by linarith [fine_max hx] : fine x ≤ 1) w
    apply le_trans _ (mul_le_mul_of_nonneg_right g (by linarith))
    unfold fine
    field_simp
    have b : 2*x ≤ (2*x+100-1)*(1-y) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right b hy]
  have r : 1/x^2 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have q : 3 ≤ a-(1-fine x)*b-1/x^2*a := by
    linarith only [z,ha,small,mul_nonneg (fine_pos p).le hb,
      mul_le_mul_of_nonneg_right r (hb.trans hu)]
  nlinarith

theorem fourth_factor (hx : 1000 ≤ x) (hy : 0 ≤ y) (uy : y ≤ 1/2) (ha : x*y ≤ a)
    (hu : b ≤ a) :
    4*y ≤ (a-(1-10/x)*b-1/x^2*a)*(1-y) := by
  have p : 0 < x := by linarith
  have w : 1/x^2 ≤ 10/x := by field_simp;linarith
  have g := extraction_factor ha hu (by rw [div_le_iff₀ p];linarith : 10/x ≤ 1) w
  apply le_trans _ (mul_le_mul_of_nonneg_right g (by linarith))
  rw [show (10/x-1/x^2)*(x*y) = (10-1/x)*y by field_simp]
  have k : 1/x ≤ 1 := by rw [div_le_iff₀ p];linarith
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hy
