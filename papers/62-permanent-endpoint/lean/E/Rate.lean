module
public import E.Bounds

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical

def level (x s : ℝ) := 1-2/x-1000/x^2-4/√s
def speed (x s W : ℝ) := if W ≤ 2 then 100/W else level x s
def stay (l c x s W : ℝ) := if s ≤ 1000 then 1-c*l*s else 1/(1+l*s*speed x s W)

structure Rate (l c x s W K t : ℝ) : Prop where
  lp : 0 < l
  cp : 0 < c
  cu : c ≤ 1/4
  thick : 1000 ≤ x
  sp : 1 ≤ s
  wp : 0 < W
  kp : 1000 ≤ K
  low : s ≤ K → 2*l*s ≤ 1/x^2
  early : s ≤ K → 2 < W
  tail : K < s → exp (-((1/x^2)^2/8)*(s/2)) ≤ t
  tp : 0 ≤ t

namespace Rate
variable {l c x s W K t : ℝ}

theorem xp (h : Rate l c x s W K t) : 0 < x := by linarith [h.thick]
theorem ps (h : Rate l c x s W K t) : 0 < s := by linarith [h.sp]
theorem narrow (h : Rate l c x s W K t) : 1/x^2 ≤ 1/1000 := by
  rw [div_le_iff₀ (by have := h.xp; positivity)]
  nlinarith [h.thick]

theorem slow (h : Rate l c x s W K t) (a : s ≤ 1000) : 2*l*s ≤ 1 :=
  (h.low (a.trans h.kp)).trans (h.narrow.trans (by norm_num))

theorem level_range (hx : 1000 ≤ x) (hs : 1000 < s) :
    1/2 ≤ level x s ∧ level x s ≤ 1 := by
  have p : 0 < x := by linarith
  have q : 0 < s := by linarith
  have z : 30 ≤ √s := by rw [Real.le_sqrt (by norm_num) q.le];linarith
  have a : 2/x ≤ 1/100 := by rw [div_le_iff₀ p];linarith
  have b : 1000/x^2 ≤ 1/100 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have d : 4/√s ≤ 1/5 := by rw [div_le_iff₀ (by positivity)];linarith
  unfold level
  constructor
  · linarith
  exact (sub_le_self _ (by positivity)).trans ((sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity)))

theorem speed_min (h : Rate l c x s W K t) (a : 1000 < s) : 1/2 ≤ speed x s W := by
  rw [speed]
  split
  · rw [le_div_iff₀ h.wp];linarith
  exact (level_range h.thick a).1

theorem range (h : Rate l c x s W K t) :
    0 ≤ stay l c x s W ∧ stay l c x s W ≤ 1 := by
  have p := h.lp
  have q := h.ps
  have u := h.cp
  rw [stay]
  split
  next a =>
    have b := mul_le_mul_of_nonneg_right h.cu (mul_pos p q).le
    constructor <;> linarith only [h.slow a,b,mul_pos u (mul_pos p q)]
  next a =>
    have z : 0 < speed x s W := by linarith [h.speed_min (lt_of_not_ge a)]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by have := mul_pos (mul_pos p q) z;linarith) |>.trans (by norm_num)⟩

theorem regular (h : Rate l c x s W K t) (a : 2 < W) (b : l*s ≤ 1) :
    1/2 ≤ stay l c x s W := by
  have z := mul_pos h.lp h.ps
  rw [stay]
  split
  next => linarith only [mul_le_mul_of_nonneg_right h.cu z.le,b]
  next g =>
    rw [speed,ite_eq_right (not_le.mpr a)]
    obtain ⟨u,v⟩ := level_range h.thick (not_le.mp g)
    have e : 0 < level x s := by linarith
    exact one_div_le_one_div_of_le (by linarith [mul_pos z e])
      (by linarith [mul_le_mul_of_nonneg_left v z.le])
