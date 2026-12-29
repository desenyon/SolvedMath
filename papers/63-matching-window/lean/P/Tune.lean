module
public import P.Recipe

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem pick_delta (A : Parameters) {κ : ℝ} (kp : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ 1 ≤ κ*stopWall A δ := by
  let z := A.C-6-log (1/κ)/A.a
  let δ := min (1/1000) (exp z/200)
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,dp,min_le_left _ _,?_⟩
  have l : log (200*δ) ≤ z := (log_le_iff_le_exp (by positivity)).mpr (by
    linarith only [show δ ≤ exp z/200 from min_le_right _ _])
  unfold z at l
  have b : log (1/κ)/A.a ≤ A.C-6-log (200*δ) := by linarith
  rw [div_le_iff₀ A.ap] at b
  rw [mul_comm,← div_le_iff₀ kp,stopWall,← log_le_iff_le_exp (by positivity)]
  linarith

def spanU (c T : ℝ) := exp (T+5-c)
def powerAt (δ T : ℝ) := 2*T/δ

theorem span_top (c : ℝ) : Tendsto (spanU c) atTop atTop := by
  apply tendsto_exp_atTop.comp (f:=fun T => T+5-c)
  exact tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (b-5+c)] with x h
    linarith

theorem pay_high {δ : ℝ} (dp : 0 < δ) (c : ℝ) :
    ∀ᶠ T : ℝ in atTop, floorB (powerAt δ T)+2 ≤ δ*spanU c T := by
  have k := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul ((2000/δ)^2)).add
    (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  simp only [mul_zero,_root_.add_zero] at k
  filter_upwards [k.eventually_le_const (show 0 < δ*exp (5-c) by positivity)] with T h
  apply le_of_mul_le_mul_right _ (exp_pos (-T))
  rw [mul_assoc δ,spanU,← exp_add,show T+5-c+-T=5-c by ring,powerAt,floorB]
  linarith only [h,show (1000*(2*T/δ))^2*exp (-T)=(2000/δ)^2*(T^2*exp (-T)) by ring]

theorem pay_low {δ : ℝ} (dp : 0 < δ) (c : ℝ) :
    Tendsto (fun T => amplification (spanU c T)*exp (-(δ*powerAt δ T))) atTop (𝓝 0) := by
  have k := ((tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (5-c))).add
    (tendsto_exp_neg_atTop_nhds_zero.pow 2)).const_mul (exp 3)
  norm_num at k
  apply k.congr'
  filter_upwards with T
  rw [amplification,spanU,powerAt,mul_div_cancel₀ _ dp.ne',mul_assoc,add_mul,one_mul,
    ← exp_add,← exp_add,show T+5-c+-(2*T)=5-c+-T by ring,
    show -(2*T)= -T + -T by ring,exp_add (-T) (-T),sq]

