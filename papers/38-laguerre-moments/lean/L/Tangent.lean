module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Lag.Cert
open Real

def yield5 (M : ℝ) := M^2 * √M
def fee (V : ℝ) : ℝ := 3/40 * (1+1/(V*√V))
def tilt (A M : ℝ) := √((M+A)/(2*M))
def lower (D : ℝ) := min D (3*D/2)
def Target (t A M R D V : ℝ) :=
  (1-2*t)*fee V*yield5 M ≤ tilt A M * (R*(2*A-M)+D*((M+2*A)/(M+A)))
def Tangent (t R r u : ℝ) := (2*t-1)*(3/16)*(r^3+u^3)-R
def charge (t V r u : ℝ) := (2*t-1)*(9/80)*(r^5+V*u^5)

variable {A M V t R D r u : ℝ}

theorem tangent {y : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (5*r^3*y-3*r^5)/2 ≤ yield5 y := by
  have h : 0 ≤ (√y-r)^2 * (2*√y^3 + 4*r*√y^2 + 6*r^2*√y+3*r^3) := by positivity
  have e : (√y-r)^2 * (2*√y^3 + 4*r*√y^2 + 6*r^2*√y+3*r^3) =
      2*(√y^2)^2*√y - 5*r^3*√y^2 + 3*r^5 := by ring
  rw [e,sq_sqrt hy] at h
  unfold yield5
  linarith

theorem support (hM : 0 < M) (hV : 0 < V) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (3/16)*(r^3+u^3)*M-(9/80)*(r^5+V*u^5) ≤ fee V*yield5 M := by
  have hm := tangent hM.le hr
  have hv := mul_le_mul_of_nonneg_left (tangent (div_pos hM hV).le hu) hV.le
  have e : fee V*yield5 M = (3/40)*(yield5 M + V*yield5 (M/V)) := by
    unfold fee yield5
    rw [sqrt_div hM.le]
    have := sqrt_pos.mpr hV
    field_simp
  rw [e]
  have he : V*((5*u^3*(M/V)-3*u^5)/2) = (5*u^3*M-3*V*u^5)/2 := by
    field_simp
  rw [he] at hv
  linarith

theorem lower_le (hA : 0 < A) (hM : A ≤ M) (D : ℝ) :
    lower D ≤ D*((M+2*A)/(M+A)) := by
  have hp : 0 < M+A := by linarith
  rcases le_total 0 D with h|h
  · refine (min_le_left D (3*D/2)).trans ?_
    exact le_mul_of_one_le_right h ((one_le_div hp).mpr (by linarith))
  refine (min_le_right D (3*D/2)).trans ?_
  rw [show 3*D/2 = D*(3/2) by ring]
  exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hp).mpr (by linarith)) h

theorem tilt_range (hA : 0 < A) (hM : A ≤ M) :
    0 < tilt A M ∧ tilt A M ≤ 1 := by
  have hp := hA.trans_le hM
  unfold tilt
  exact ⟨by positivity, (sqrt_le_left (by norm_num : (0:ℝ)≤1)).mpr
    ((div_le_iff₀ (by positivity)).mpr (by linarith))⟩

theorem upper_t (hA : 0 < A) (hM : A ≤ M) (hV : 0 < V) (ht : 1 ≤ 2*t)
    (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h : 0 ≤ 2*R*A + lower D - charge t V r u + Tangent t R r u * M) :
    Target t A M R D V := by
  have hp := hA.trans_le hM
  have he := mul_le_mul_of_nonneg_left (support hp hV hr hu) (sub_nonneg.mpr ht)
  have hk := lower_le hA hM D
  have hb : (1-2*t)*fee V*yield5 M ≤ R*(2*A-M)+D*((M+2*A)/(M+A)) := by
    unfold charge Tangent at h
    linarith
  obtain ⟨h₁,h₂⟩ := tilt_range hA hM
  have hn : (1-2*t)*fee V*yield5 M ≤ 0 := by
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by unfold fee yield5;positivity)
  exact (le_mul_of_le_one_left hn h₂).trans (mul_le_mul_of_nonneg_left hb h₁.le)

theorem envelope {P G X : ℝ} (hA : 0 < A) (hM : A ≤ M) (hX : M^2=A^2+X)
    (hb : 0 ≤ P + G*A)
    (he : 0 ≤ G ∨ 0 ≤ 2*A*(P+G*A)+G*X) :
    0 ≤ P + G*M := by
  rcases le_total 0 G with hg|hg
  · exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hM hg) _)
  have hh : 0 ≤ 2*A*(P+G*A)+G*X := by
    rcases he with h|h
    · simp only [le_antisymm hg h,zero_mul,add_zero] at hb ⊢
      positivity
    · exact h
  have hk := mul_nonpos_of_nonpos_of_nonneg hg (sq_nonneg (M-A))
  apply nonneg_of_mul_nonneg_right _ hA
  linarith [congrArg (G * ·) hX]

def Upper (t A X R D V r u : ℝ) : Prop :=
  let P := 2*R*A + lower D - charge t V r u
  let G := Tangent t R r u
  0 ≤ P+G*A ∧ (0 ≤ G ∨ 0 ≤ 2*A*(P+G*A)+G*X)

theorem Upper.prove {X : ℝ} (hc : Upper t A X R D V r u) (hA : 0 < A)
    (hM : A ≤ M) (hX : M^2=A^2+X) (hV : 0 < V) (ht : 1 ≤ 2*t)
    (hr : 0 ≤ r) (hu : 0 ≤ u) :
    Target t A M R D V :=
  upper_t hA hM hV ht hr hu (envelope hA hM hX hc.1 hc.2)
end Lag.Cert
