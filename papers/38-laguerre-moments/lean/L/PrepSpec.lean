module
public import L.Fringe
public import L.SummitSpec
@[expose] public section
noncomputable section
namespace Lag.Pack
open Wide Real Set Cert

def Input (far : Bool) (p b u : ℝ) :=
  if far then 32 ≤ meridian p b ∧ u = ratioQ p b
  else meridian p b ≤ 32 ∧ u = meridian p b

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs
theorem shade_rep {d c : Box} {D C : ℝ} (hd : Rep s d D) (hc : Rep s c C) :
    Rep s (shadeB d c) (shade D C) :=
  ((one_rep hs).add (hd.mul hs hd)).sub (((two_rep hs).mul hs hd).mul hs hc)

variable {p b u : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π) (ha : 3 < meridian p b)
    {a : Box} {C S : DB} (hc : Dual s C (cosD (b^2))) (hv : Dual s S (sinD (b^2)))
include hc hv hb

theorem rate_rep {d q g : Box} (hd : Rep s d (fog p b)) (hq : Rep s q (ratioQ p b))
    (hg : Rep s g p) :
    Rep s (rateB g q d C.v S.v (-S.w)) (fall p b) := by
  have hC := hc.1
  have hS := hv.1
  rw [←(circle_marks hb.1).1.1] at hC
  rw [←(circle_marks hb.1).2.1] at hS
  have hH := shade_rep hs hd hC
  have hN := ((rep_neg hs hv.2).sub ((hq.mul hs hg).mul hs hS)).mul hs hH
  have hD := hd.mul hs hd
  have hP := (((two_rep hs).mul hs hd).sub (hC.mul hs ((one_rep hs).add hD))).sub
    (hS.mul hs hH)
  exact hN.div hs ((hq.mul hs hP).add (hS.mul hs ((one_rep hs).sub hD)))

include hp
theorem heart_rep {d e : Box} (hd : Rep s d (fog p b))
    (he : Rep s e (meridian p b*fog p b)) :
    Rep s (heartB d e C.v S.v) p := by
  have hC := hc.1
  have hS := hv.1
  rw [←(circle_marks hb.1).1.1] at hC
  rw [←(circle_marks hb.1).2.1] at hS
  have h := (((one_rep hs).sub (hd.mul hs hd)).sub
    (((two_rep hs).mul hs he).mul hs hS)).div hs (shade_rep hs hd hC)
  change Rep s _ (heart (fog p b) (meridian p b*fog p b) (cos b) (sinc b)) at h
  rw [←constant_ratio hp hb] at h
  exact h

include ha
theorem prepared {far : Bool} (hu : Rep s a u) (h : Input far p b u) :
    let m := prepare far a C S
    Rep s m.1 p ∧ Dual s m.2.1 (dJet p b) ∧ Dual s m.2.2 (qJet p b) := by
  cases far
  · obtain ⟨he,rfl⟩ : meridian p b ≤ 32 ∧ u = meridian p b := h
    have hd := exp_neg_rep hs hu (by rw [abs_le];constructor <;> linarith)
    have hg := heart_rep hs hp hb hc hv hd (hu.mul hs hd)
    have hq := (one_rep hs).div hs hu
    have hw := rate_rep hs hb hc hv hd hq hg
    dsimp only [prepare,Bool.false_eq_true,↓reduceIte]
    exact ⟨hg,⟨hd,hd.mul hs hw⟩,hq,(hq.mul hs hq).mul hs hw⟩
  obtain ⟨he,rfl⟩ : 32 ≤ meridian p b ∧ u = ratioQ p b := h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := veil hp hb he
  have hd := rep_tiny hs h₁
  dsimp only [prepare,↓reduceIte]
  exact ⟨heart_rep hs hp hb hc hv hd (rep_tiny hs h₂),⟨hd,rep_tiny hs h₃⟩,rep_quiet hs hu h₄⟩

omit hc hv in
theorem summit_ok {far : Bool} {e f : Box} {t : ℝ} {hint : Hint}
    (hu : Rep s a u) (hx : Rep s e (b^2)) (ht : Rep s f t)
    (h : Input far p b u) (hr : region t hint) (hh : summit far a e f hint = true) :
    wideRule p b t := by
  have h₀ := x_budget hb
  obtain ⟨hC,hS⟩ := circle_reps hs hx h₀
  unfold cloud at hC
  unfold wind at hS
  obtain ⟨hg,hd,hq⟩ := prepared hs hp hb ha hC hS hu h
  dsimp only [summit] at hh
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hh
  exact pre_gate hs hg hx ht hd hq hC hS hint h₀ hr h₁ h₂
end Lag.Pack
