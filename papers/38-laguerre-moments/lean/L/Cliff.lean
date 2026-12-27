module
public import L.PeakEngine
public import L.WideParity
@[expose] public section
namespace Lag.Pack
open Cert Wide Real Set

def cloud (x : Box) := (dd 0 (xBox x) false 0 12).1
def wind (x : Box) := (dd 0 (xBox x) true 0 12).1
def cliff (p : Pane) :=
  let e := p.enc 1
  let T := -(wind e).w
  (T-fixed 1 16).green && (num 20*(wind e).v-(cloud e).v-num 9*T).green

noncomputable section
theorem circle_reps {s : ℕ → ℝ} (hs : Model keep s) {e : Box} {x : ℝ}
    (he : Rep s e x) (hx : |x| ≤ 10) :
    Dual s (cloud e) (cosD x) ∧ Dual s (wind e) (sinD x) := by
  have hg : Good 0 (xb x) := by simp [Good,xb,hx];norm_num
  have hz : Dual s 0 0 := ⟨rep_zero hs,rep_zero hs⟩
  have hb : Dual s (xBox e) (xb x) := ⟨he,two_rep hs⟩
  exact ⟨(dd_spec hs hz hb false (good_tri hg) 0 12 rfl).1,(dd_factors hs hz hb hg).2.1⟩

theorem x_budget {b : ℝ} (hb : b ∈ Ioo 0 π) : |b^2| ≤ 10 := by
  rw [abs_of_nonneg (sq_nonneg b)]
  have hh := (sq_lt_sq₀ hb.1.le pi_pos.le).mpr hb.2
  linarith [pi_limit]

def SlopeGood (b : ℝ) := 1/16 < dropS b ∧ cos b + 9*dropS b < 20*sinc b
def OnCliff (p : Pane) := ∀ ⦃b⦄, b ∈ Ioo 0 π → p.Has (b^2) → SlopeGood b

theorem cliff_ok (p : Pane) (h : cliff p = true) : OnCliff p := by
  intro b hb hp
  obtain ⟨v,hv,he⟩ := hp.param
  have hs := grid_model hv (show |(0:ℝ)| ≤ 1 by norm_num) (show |(0:ℝ)| ≤ 1 by norm_num)
  have hz : Rep (grid v 0 0) (p.enc 1) (b^2) := Pane.Has.rep hs (by decide) (by decide) (by rwa [grid_left])
  obtain ⟨hc,ht⟩ := circle_reps hs hz (x_budget hb)
  obtain ⟨hy,hw⟩ := circle_marks hb.1
  have hn : Rep (grid v 0 0) (fixed 1 16) (1/16) := by
    simpa using rep_fixed hs (m:=1) (n:=16) (by decide) (by decide)
  have h₁ : Rep (grid v 0 0) (num 20) 20 := by simpa using rep_num hs 20
  have h₂ : Rep (grid v 0 0) (num 9) 9 := by simpa using rep_num hs 9
  dsimp only [cliff] at h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h
  have hT := rep_neg hs ht.2
  have hl := (hT.sub hn).positive hs h₃
  have hr := (((h₁.mul hs ht.1).sub hc.1).sub (h₂.mul hs hT)).positive hs h₄
  rw [SlopeGood,hy.1,hw.1,dropS]
  constructor <;> linarith

theorem join_cliff {i m j : ℕ} (hl : OnCliff ⟨i,m⟩) (hr : OnCliff ⟨m,j⟩) :
    OnCliff ⟨i,j⟩ := fun _ hb hp => (bisect hp m).elim (hl hb) (hr hb)

end
end Lag.Pack
