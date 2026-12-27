module
public import M.Cases

@[expose] public section
noncomputable section
namespace Modulus
open Real
variable {m a : ℝ}

theorem low_connect {p q : ℝ} (hm : m ≤ 2/5) (ha : 0 ≤ a)
    (hp : 3/20 ≤ p) (hv : 2*m/3 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ m) (hu : a ≤ q)
    (hl : meets m p 0) (hr : meets m q (lo m q)) :
    meets m a (credit m a) := by
  rcases le_total a p with h|h
  · exact meets_mono (by linarith) ha h (hpq.trans hq) (credit_nn _ _) hl
  apply meets_between (by linarith) (by linarith) h hu hq hl hr
  intro u v hu' _ hs he
  rw [credit,ite_eq_left (hp.trans h),ite_eq_left hm]
  apply le_trans _ (le_max_right _ _)
  have hx : 2*m/3 ≤ p := hv
  unfold lo
  nlinarith [mul_le_mul_of_nonneg_left hx hu',congrArg (m * ·) hs]

theorem main_range (hl : 9/1000 ≤ m) (hm : m ≤ 1) (ha : 0 ≤ a)
    (ham : a ≤ m) (hu : a ≤ 1/4) : meets m a (credit m a) := by
  rcases le_total m (3/20) with h|h
  · exact meets_mono hm ha ham le_rfl (credit_nn _ _) (caseA hl h)
  rcases le_total m (9/40) with i|i
  · exact low_connect (by linarith) ha le_rfl (by linarith) h le_rfl ham
      (caseB h i) (caseD h (by linarith))
  rcases le_total m (1/4) with j|j
  · exact low_connect (by linarith) ha (by linarith) le_rfl (by linarith)
      le_rfl ham (caseC i (by linarith)) (caseD h j)
  rcases le_total m (3/8) with k|k
  · exact low_connect (by linarith) ha (by linarith) le_rfl (by linarith)
      j hu (caseC i k) (caseE j k)
  by_cases u : m ≤ 2/5
  · exact meets_mono hm ha hu j (credit_nn _ _) (caseF k u)
  have h' := le_of_not_ge u
  have he : 3/20 ≤ kink m := by unfold kink; linarith
  have hk : kink m ≤ m := by unfold kink; linarith
  rcases le_total a (kink m) with e|e
  · exact meets_mono hm ha e hk (credit_nn _ _) (caseG h' hm)
  apply meets_between hm (by linarith) e hu j (caseG h' hm) (caseH h' hm)
  intro b v _ _ hs hz
  rw [credit,ite_eq_left (he.trans e),ite_eq_right u]
  apply le_trans _ (le_max_right _ _)
  unfold hi line
  unfold kink at hz
  nlinarith [congrArg (m * ·) hs]

theorem scalar_gap : ScalarGap lower := by
  intro r m a hr hm hu ha ham _h1 hq
  have hb := half_bound (show 0 ≤ (m+a)/2 by linarith) (by linarith) hu.le
  have hn := credit_nn m a
  rcases le_total r (1/10) with h|h
  · linarith [small_lower hr h,half_log hm.le hu.le hr,log_le_sub_one_of_pos
      (show 0 < 1+r^2 by positivity)]
  rcases le_total m (9/1000) with e|e
  · have ht := caseA (m:=9/1000) le_rfl (by norm_num) r hr
    have he (t : ℝ) : entropy2 t + curve t t = entropy2 t / 2 := by
      unfold curve tri entropy2
      rw [show (t+t)/2=t by ring,sub_self,zero_div,sub_add_cancel,add_zero,add_zero,
        show xl 1 = 0 by simp [xl],show xl 0 = 0 by simp [xl]]
      ring
    linarith [small_row hm.le e h,he (9/1000)]
  have ht := main_range e hu.le ha ham hq r hr
  rw [bound3,show m-(m+a)/2 = (m-a)/2 by ring]
  unfold curve at ht
  linarith

end Modulus
