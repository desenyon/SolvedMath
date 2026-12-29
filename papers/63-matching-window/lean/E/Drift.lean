module
public import E.Saving

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s : ℝ}

theorem base_drift {m v : ℝ} (r : Ready D) (z : Room D n) (sp : 1 ≤ s)
    (merge : D.wall (n-1) s ≤ (1+m+2*D.l^2)*D.wall n s)
    (same : D.wall n (s+1) ≤ (1-v)*D.wall n s)
    (saving : D.stayAt n s * (m+D.saving s) ≤ (1-D.stayAt n s)*v+D.leak n) :
    D.stayAt n s * D.wall (n-1) s + (1-D.stayAt n s)*D.wall n (s+1) ≤
      D.wall n s + (3*D.leak n-D.stayAt n s*D.saving s)*D.wall n s := by
  obtain ⟨p,q⟩ : 0 ≤ D.stayAt n s ∧ D.stayAt n s ≤ 1 := (z.rate r sp).range
  have g := (wall_pos D n s).le
  linarith only [mul_le_mul_of_nonneg_left merge p,
    mul_le_mul_of_nonneg_left same (sub_nonneg.mpr q),mul_le_mul_of_nonneg_right saving g,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg D.l) q) g,
    mul_le_mul_of_nonneg_right (z.leak_floor r) g]

theorem drift (r : Ready D) (z : Room D n) (sp : 1 ≤ s) :
    D.stayAt n s * D.wall (n-1) s + (1-D.stayAt n s)*D.wall n (s+1) ≤
      D.wall n s + (3*D.leak n-D.stayAt n s*D.saving s)*D.wall n s := by
  rcases le_or_gt (D.root n s) 2 with w|w
  · exact base_drift r z sp (merge_late r z sp) (same_late r (z.np r) sp w)
      (late_balance r z sp w)
  exact base_drift r z sp (merge_early r z sp w) (same_early r (z.np r) sp w)
    (early_balance r z sp w)

def mist (D : Data) (n : ℝ) := 1/(D.l*n)^2
def A (D : Data) (n s : ℝ) := (1-D.mist n)*D.stayAt n s
def Bstep (D : Data) (n s : ℝ) := (1-D.mist n)*(1-D.stayAt n s)
def reserve (D : Data) (n s : ℝ) := D.A n s * D.saving s * D.wall n s

theorem mix_drift (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (h : D.wall n s ≤ 1) :
    D.A n s * D.wall (n-1) s + D.mist n * D.wall (n-1) s +
      D.Bstep n s * D.wall n (s+1) + D.reserve n s ≤ D.wall n s + 5*D.leak n := by
  have f : 0 ≤ D.mist n := by unfold mist; positivity
  have q : D.mist n ≤ 1 := (z.rate r sp).narrow.trans (by norm_num)
  have a : D.mist n * D.l = D.leak n := by rw [mist,leak]; ring
  have lp := r.lp
  have b : D.a*D.l+2*D.l^2 ≤ 2*D.l := by
    linarith only [mul_le_mul_of_nonneg_right r.al lp.le,
      mul_le_mul_of_nonneg_right r.small lp.le,lp]
  have y : D.wall (n-1) s ≤ D.wall n s + 2*D.l := by
    linarith only [merge_late r z sp,mul_le_mul_of_nonneg_right b (wall_pos D n s).le,
      mul_le_mul_of_nonneg_left h lp.le]
  have d := mul_le_of_le_one_right (z.leak_pos r).le h
  unfold reserve Bstep A
  linarith only [mul_le_mul_of_nonneg_left (drift r z sp) (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_left y f,a,d,mul_nonneg f (mul_nonneg (z.leak_pos r).le
      (wall_pos D n s).le)]
