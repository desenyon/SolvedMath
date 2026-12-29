module
public import P.Middle

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data
variable {b s u v : ℝ}

def floorB (b : ℝ) := (1000*b)^2
def heightB (b u s : ℝ) := b*(log u-log s+100/√s)
def potential (b u s : ℝ) := exp (heightB b u s)
def gainB (b s : ℝ) := b*(1+12/√s)/s

theorem potential_pos (b u s : ℝ) : 0 < potential b u s := exp_pos _

theorem under (bp : 1 ≤ b) (up : 0 < u) (sp : 0 < s)
    (h : potential b u s ≤ 1) : u ≤ s := by
  rw [potential,exp_le_one_iff,heightB] at h
  have a := nonpos_of_mul_nonpos_right h (show 0 < b by linarith)
  rw [← log_le_log_iff up sp]
  linarith [show 0 ≤ 100/√s by positivity]

structure LargeS (b s : ℝ) : Prop where
  bp : 1 ≤ b
  high : floorB b ≤ s

namespace LargeS

theorem sq (h : LargeS b s) : 1000000*b^2 ≤ s := by
  have a := h.high
  unfold floorB at a
  linarith

theorem tall (h : LargeS b s) : 1000000*b ≤ s := by nlinarith only [h.sq,h.bp]
theorem big (h : LargeS b s) : 1000000 ≤ s := by linarith [h.tall,h.bp]
theorem sp (h : LargeS b s) : 0 < s := by linarith [h.big]
theorem pos (h : LargeS b s) : 0 < b := by linarith [h.bp]
theorem root (h : LargeS b s) : 1000*b ≤ √s :=
  le_sqrt (by linarith [h.bp]) h.sp.le |>.mpr h.high

theorem gain (h : LargeS b s) : 0 < gainB b s ∧ gainB b s ≤ 2*b/s := by
  have p := h.pos
  have z := h.sp
  have k := sqrt_pos.mpr z
  have j : 12/√s ≤ 1 := by rw [div_le_iff₀ k];linarith [h.root,h.bp]
  rw [gainB]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by nlinarith) z.le⟩

theorem advance (h : LargeS b s) (u : ℝ) :
    gainB b s + 2*(gainB b s)^2 ≤ heightB b u s - heightB b u (s+1) := by
  have p := h.sp
  have z := sqrt_pos.mpr p
  have bp := h.pos
  have g := log_tangent p (show 0 < s+1 by linarith)
  rw [show s-(s+1) = -1 by ring,neg_div] at g
  have j := (root_step (show 1 ≤ s by linarith [h.big])).1
  have t : 1/s-1/(s+1) ≤ 1/(s*√s) := by
    field_simp; nlinarith [sq_sqrt p.le]
  have a : 2*(2*b/s)^2 ≤ b/(s*√s) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h.root z.le,sq_sqrt p.le,mul_pos bp z]
  have d := pow_le_pow_left₀ h.gain.1.le h.gain.2 2
  have k : gainB b s = b/s+12*b/(s*√s) := by unfold gainB;field_simp
  unfold heightB
  have f := mul_le_mul_of_nonneg_left g bp.le
  have m := mul_le_mul_of_nonneg_left j bp.le
  have e := mul_le_mul_of_nonneg_left t bp.le
  simp only [div_eq_mul_inv,mul_inv_rev] at d k a f m e ⊢
  norm_num at m
  linarith only [d,k,a,f,m,e,show 0 ≤ b*(√s)⁻¹*s⁻¹ by positivity]

theorem power_gain (h : LargeS b s) (u : ℝ) :
    potential b u (s+1) ≤ (1-gainB b s)*potential b u s := by
  have y := h.gain.2.trans (show 2*b/s ≤ 1/2 by
    rw [div_le_iff₀ h.sp];linarith [h.tall,h.bp])
  unfold potential
  rw [← div_le_iff₀ (exp_pos _),← exp_sub,← neg_sub,exp_neg,← one_div,
    div_le_iff₀ (exp_pos _)]
  have g := mul_le_mul_of_nonneg_left ((add_le_add_left (h.advance u) 1).trans (add_one_le_exp _))
    (show 0 ≤ 1-gainB b s by linarith)
  linarith only [g,mul_le_mul_of_nonneg_right y (sq_nonneg (gainB b s))]
