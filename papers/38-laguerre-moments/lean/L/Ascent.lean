module
public import L.Steep
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Real Divided

theorem start_signal (top : Bool) (i : Index) :
    measureAt top i 0 (π^2) (timeAt top 0) = 0 := by
  cases top <;> cases i <;>
    simp [measureAt,score,timeAt,real_zero,cost_zero,lower_zero,upper_zero]

theorem paced (top : Bool) (v : ℝ) :
    Track v ⟨timeAt top v,pace top⟩ (timeAt top) := by
  refine ⟨rfl,?_⟩
  simpa only [one_mul] using! (((hasDerivAt_id' v).mul_const (pace top)).const_add
    (if top then (1:ℝ) else 0))

theorem reflected (x : ℝ) :
    Track (π^2-x) ⟨x,-1⟩ (fun q => π^2-q) :=
  ⟨sub_sub_cancel _ _,(hasDerivAt_id' _).const_sub _⟩

theorem steps_ok {s : ℕ → ℝ} (hs : Model keep s) {a b e : Box} {u x v : ℝ}
    {top : Bool} (ha : Rep s a u) (hb : Rep s b x) (he : Rep s e (timeAt top v))
    (hu : |u| ≤ 9) (hx : |x| ≤ 10) (hc : steps top a b e = true) (i : Index) :
    Steep (measureAt top i) top u x v := by
  rw [steps,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at hc
  have hm : Dual s ⟨a,num 1⟩ ⟨u,1⟩ := ⟨ha,one_rep hs⟩
  have hn : Dual s ⟨b,-num 1⟩ ⟨x,-1⟩ := ⟨hb,rep_neg hs (one_rep hs)⟩
  have ht : Dual s ⟨e,if top then -fixed 1 8 else fixed 1 8⟩ ⟨timeAt top v,pace top⟩ := by
    have hp : Rep s (fixed 1 8) (1/8) := by
      simpa using rep_fixed hs (m:=1) (n:=8) (by decide) (by decide)
    refine ⟨he,?_⟩
    cases top
    · exact hp
    exact rep_neg hs hp
  have hu' := Dual.fix hs ha
  have hx' := Dual.fix hs hb
  have he' := Dual.fix hs he
  obtain ⟨hd,h₁⟩ := rising_ok hs hm hx' he' ⟨hu,hx,by norm_num,by norm_num⟩
    (by norm_num) hc.1.1
  obtain ⟨_,h₂⟩ := rising_ok hs hu' hn he' ⟨hu,hx,by norm_num,by norm_num⟩
    (by norm_num) hc.1.2
  obtain ⟨_,h₃⟩ := rising_ok hs hu' hx' ht ⟨hu,hx,by norm_num,by norm_num⟩
    (by norm_num) hc.2
  have ht' (q) := Track.const q (timeAt top v)
  have hi : Track u ⟨u,1⟩ (fun q => q) := ⟨rfl,hasDerivAt_id' _⟩
  exact ⟨⟨_,h₁ i,track_signal top i hi (Track.const _ x) (ht' _) hd⟩,
    ⟨_,h₂ i,track_signal top i (Track.const _ u) (reflected x) (ht' _) hd⟩,
    ⟨_,h₃ i,track_signal top i (Track.const _ u) (Track.const _ x) (paced top v) hd⟩⟩

theorem rising_edge {top : Bool} {u x t : ℝ} (hf : Foot top u x t) (hx : x < π^2)
    (h : ramps top = true) (i : Index) : 0 < measureAt top i u x t := by
  apply corner_ascent (start_signal top i) hf hx
  intro a b v hv
  obtain ⟨hu,hx,ht⟩ := hv.grid
  obtain ⟨s,hs,ha,hb,he⟩ := assigned hu hx ht
  dsimp only [ramps] at h
  exact steps_ok hs ha hb he hv.bounds.1 hv.bounds.2.1 (Bool.and_eq_true_iff.mp h).2 i

end Lag.Pack
