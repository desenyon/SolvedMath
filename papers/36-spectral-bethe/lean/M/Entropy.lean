module
public import M.Log
@[expose] public section
noncomputable section
namespace Spectral
open Real Set
set_option maxHeartbeats 1300000

def W (x : ℝ) := (1-x)*log (1-x)+(1/2+log 2-11/60)*x-9/20*x^2-11/30*x^3
def dW (x : ℝ) := -log (1-x)-1/2+log 2-11/60-9/10*x-11/10*x^2
def ddW (x : ℝ) := 1/(1-x)-9/10-11/5*x

theorem w_deriv {x : ℝ} (hx : x < 1) : HasDerivAt W (dW x) x := by
  have i := hasDerivAt_id' x
  have a := (hasDerivAt_const x (1:ℝ)).sub i
  have nn := (sub_pos.mpr hx).ne'
  convert ((((a.mul (a.log nn)).add (i.const_mul (1/2+log 2-11/60))).sub
    ((i.pow 2).const_mul (9/20))).sub ((i.pow 3).const_mul (11/30))) using 1
  · rfl
  dsimp [dW]
  field_simp
  ring

theorem dw_deriv {x : ℝ} (hx : x < 1) : HasDerivAt dW (ddW x) x := by
  have i := hasDerivAt_id' x
  have a := (hasDerivAt_const x (1:ℝ)).sub i
  have nn := (sub_pos.mpr hx).ne'
  convert ((((((a.log nn).neg.sub_const (1/2)).add_const (log 2)).sub_const (11/60)).sub
    (i.const_mul (9/10))).sub ((i.pow 2).const_mul (11/10))) using 1
  · rfl
  dsimp [ddW]
  ring

theorem dd_id {x : ℝ} (hx : x < 1) :
    (1-x)*ddW x = (x-1/2)*(11/5*x-1/5) := by
  unfold ddW
  field_simp
  ring

theorem dw_dec {x y : ℝ} (h : 1/11 ≤ x) (e : x ≤ y) (k : y ≤ 1/2) :
    dW y ≤ dW x := by
  apply neg_le_neg_iff.mp
  refine mono_span (f:=fun z => -dW z) (d:=fun z => -ddW z) e
    (fun z hz => (dw_deriv (by linarith [hz.2] : z < 1)).neg) ?_
  intro z hz
  have a : z < 1 := by linarith [hz.2]
  apply neg_nonneg.mpr
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr a)
  rw [dd_id a]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith [hz.1])

theorem dw_inc {x y : ℝ} (e : x ≤ y) (k : y < 1) (s : y ≤ 1/11 ∨ 1/2 ≤ x) :
    dW x ≤ dW y := by
  refine mono_span (f:=dW) (d:=ddW) e (fun z hz => dw_deriv (hz.2.trans_lt k)) ?_
  intro z hz
  have a := hz.2.trans_lt k
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr a)
  rw [dd_id a]
  rcases s with u|u
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hz.2]) (by linarith [hz.2])
  · exact mul_nonneg (by linarith [hz.1]) (by linarith [hz.1])

theorem two_log : 693147/1000000 ≤ log 2 ∧ log 2 ≤ 693148/1000000 := by
  have h := log_half
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  constructor <;> linarith [h.1,h.2]

def slope := W (3/10)/(3/10)
theorem small_data : 9/1000 ≤ slope ∧ slope ≤ dW 0 ∧ dW (3/10) ≤ -1/500 := by
  have e := Cert.log_box (x:=7/10) (l:=-(356675/1000000)) (h:=-(356674/1000000))
    (by decide +kernel)
  norm_num at e
  unfold slope W dW
  rw [show (1:ℝ)-3/10=7/10 by norm_num,sub_zero,log_one]
  obtain ⟨a,b⟩ := two_log
  obtain ⟨c,d⟩ := e
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem large_data : -1/1000 ≤ W (7/10) ∧ 9/1000 ≤ dW (7/10) := by
  have e := Cert.log_box (x:=3/10) (l:=-(1203973/1000000)) (h:=-(1203972/1000000))
    (by decide +kernel)
  norm_num at e
  unfold W dW
  rw [show (1:ℝ)-7/10=3/10 by norm_num]
  obtain ⟨a,b⟩ := two_log
  obtain ⟨c,d⟩ := e
  constructor <;> linarith

theorem W_zero : W 0 = 0 := by simp [W]
theorem W_half : W (1/2) = 0 := by
  unfold W
  rw [show (1:ℝ)-1/2=1/2 by norm_num,log_div one_ne_zero (by norm_num),log_one]
  ring

theorem w_lower {x y a : ℝ} (e : x ≤ y) (k : y < 1)
    (s : ∀ z ∈ Icc x y, a ≤ dW z) : W x-a*x ≤ W y-a*y := by
  refine mono_span (f:=fun z => W z-a*z) (d:=fun z => dW z-a) e ?_
    (fun z hz => sub_nonneg.mpr (s z hz))
  intro z hz
  convert (w_deriv (hz.2.trans_lt k)).sub ((hasDerivAt_id' z).const_mul a) using 1; ring

theorem w_upper {x y a : ℝ} (e : x ≤ y) (k : y < 1)
    (s : ∀ z ∈ Icc x y, dW z ≤ a) : a*x-W x ≤ a*y-W y := by
  refine mono_span (f:=fun z => a*z-W z) (d:=fun z => a-dW z) e ?_
    (fun z hz => sub_nonneg.mpr (s z hz))
  intro z hz
  convert ((hasDerivAt_id' z).const_mul a).sub (w_deriv (hz.2.trans_lt k)) using 1; ring

theorem w_small {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 3/10) : slope*x ≤ W x := by
  have h : slope ≤ dW 0 := small_data.2.1
  by_cases hh : 1/11 ≤ x ∧ dW x ≤ slope
  · have k := w_upper (a:=slope) ex (by norm_num)
      (fun z hz => (dw_dec hh.1 hz.1 (by linarith [hz.2])).trans hh.2)
    unfold slope at k ⊢
    linarith
  have k : W 0-slope*0 ≤ W x-slope*x := by
    refine w_lower hx (by linarith) ?_
    intro z hz
    rcases le_total z (1/11) with g|g
    · exact h.trans (dw_inc hz.1 (by linarith) (.inl g))
    have ge := g.trans hz.2
    exact (le_of_not_ge (fun e => hh ⟨ge,e⟩)).trans (dw_dec g hz.2 (by linarith))
  linarith [W_zero]

theorem w_fall {x y : ℝ} (hx : 3/10 ≤ x) (le : x ≤ y) (ey : y ≤ 1/2) :
    W y + (y-x)/500 ≤ W x := by
  have k := w_upper (a:=-1/500) le (by linarith)
    (fun z hz => (dw_dec (by norm_num) (hx.trans hz.1) (hz.2.trans ey)).trans
      small_data.2.2)
  linarith

theorem w_positive {x : ℝ} (hx : 0 < x) (ex : x < 1/2) : 0 < W x := by
  rcases le_total x (3/10) with k|k
  · exact lt_of_lt_of_le (mul_pos (by linarith [small_data.1]) hx) (w_small hx.le k)
  linarith [w_fall k ex.le le_rfl,W_half]

theorem w_nonneg {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 1/2) : 0 ≤ W x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,W_zero]
  rcases ex.eq_or_lt with e|e
  · rw [e,W_half]
  exact (w_positive h e).le

theorem w_ratio {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) (hy : 3/10 ≤ y) (ey : y ≤ 1/2) :
    W y/y*x ≤ W x := by
  have yp : 0 < y := by linarith
  rcases le_total x (3/10) with k|k
  · refine le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ yp).mpr ?_) hx) (w_small hx k)
    have h := w_fall le_rfl hy ey
    have e := mul_le_mul_of_nonneg_left hy (show 0 ≤ slope by linarith [small_data.1])
    unfold slope at e ⊢
    linarith
  · refine (mul_le_mul_of_nonneg_left le (div_nonneg (w_nonneg (hx.trans le) ey) yp.le)).trans ?_
    rw [div_mul_cancel₀ _ yp.ne']
    linarith [w_fall k le ey]

theorem w_large {x : ℝ} (hx : 7/10 ≤ x) (ex : x ≤ 1) :
    0 < W x+9/1000*(1-x) := by
  rcases ex.eq_or_lt with q|q
  · rw [q];unfold W;norm_num;linarith [two_log.1]
  have h := w_lower (a:=9/1000) hx q (fun z hz =>
    large_data.2.trans (dw_inc hz.1 (hz.2.trans_lt q) (.inr (by norm_num))))
  linarith [large_data.1]

def bin (x : ℝ) := W x+W (1-x)-(x-1/2)^4
def dbin (x : ℝ) := dW x-dW (1-x)-4*(x-1/2)^3

theorem bin_deriv {x : ℝ} (hx : 0 < x) (ex : x < 1) : HasDerivAt bin (dbin x) x := by
  have i := hasDerivAt_id' x
  have z := (w_deriv (by linarith : 1-x < 1)).comp x ((hasDerivAt_const x (1:ℝ)).sub i)
  convert (((w_deriv ex).add z).sub ((i.sub_const (1/2)).pow 4)) using 1
  · rfl
  dsimp [dbin]
  ring

theorem dbin_deriv {x : ℝ} (hx : 0 < x) (ex : x < 1) :
    HasDerivAt dbin (ddW x+ddW (1-x)-12*(x-1/2)^2) x := by
  have i := hasDerivAt_id' x
  have z := (dw_deriv (by linarith : 1-x < 1)).comp x ((hasDerivAt_const x (1:ℝ)).sub i)
  convert (((dw_deriv ex).sub z).sub (((i.sub_const (1/2)).pow 3).const_mul 4)) using 1
  · rfl
  dsimp
  ring

theorem binary {x : ℝ} (hx : 1/2 < x) (ex : x < 1) : 0 < W x+W (1-x) := by
  have hd {y : ℝ} (hy : 1/2 ≤ y) (ey : y < 1) : 0 ≤ dbin y := by
    have k : dbin (1/2) ≤ dbin y := by
      refine mono_span (d:=fun z => ddW z+ddW (1-z)-12*(z-1/2)^2) hy
        (fun z hz => dbin_deriv (by linarith [hz.1]) (hz.2.trans_lt ey)) ?_
      intro z hz
      have p : 0 < z := by linarith [hz.1]
      have q := sub_pos.mpr (hz.2.trans_lt ey)
      apply nonneg_of_mul_nonneg_right _ (mul_pos p q)
      unfold ddW
      rw [sub_sub_cancel]
      have e : z*(1-z)*(1/(1-z)-9/10-11/5*z+(1/z-9/10-11/5*(1-z))-12*(z-1/2)^2)
          = (z-1/2)^2*(1+12*(z-1/2)^2) := by field_simp;ring
      rw [e]
      positivity
    rw [show dbin (1/2) = 0 by unfold dbin;rw [show (1:ℝ)-1/2=1/2 by norm_num];ring] at k
    exact k
  have k := mono_span (f:=bin) (d:=dbin) hx.le
    (fun z hz => bin_deriv (by linarith [hz.1]) (hz.2.trans_lt ex))
    (fun z hz => hd hz.1 (hz.2.trans_lt ex))
  unfold bin at k
  rw [show (1:ℝ)-1/2=1/2 by norm_num,W_half] at k
  linarith only [k,pow_pos (sub_pos.mpr hx) 4]
end Spectral
