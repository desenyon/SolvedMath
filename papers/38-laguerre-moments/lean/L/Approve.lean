module
public import L.Criterion
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Ball

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs
theorem rep_value (n : ℕ) : Rep s (valueAt n) (val n) := by
  simpa [valueAt,val] using rep_frac hs n 1024 (by decide)
theorem rep_half : Rep s (fixed 1 2) (1/2) := by
  simpa using rep_fixed hs (m:=1) (n:=2) (by decide) (by decide)

theorem check_lower {a b d : Box} {A B D : ℝ} (ha : Rep s a A) (hb : Rep s b B)
    (hd : Rep s d D) (h : testD a b d = true) : 0 ≤ A+B*lower D := by
  rw [testD,Bool.and_eq_true_iff] at h
  have hk : Rep s (fixed 3 2) (3/2) := by
    simpa using rep_fixed hs (m:=3) (n:=2) (by decide) (by decide)
  rcases le_total D (3*D/2) with he|he
  · rw [lower,min_eq_left he]
    exact (ha.add (hb.mul hs hd)).positive hs h.1 |>.le
  rw [lower,min_eq_right he]
  have hu := (ha.add ((hk.mul hs hb).mul hs hd)).positive hs h.2
  linarith

variable {a b d e f g : Box} {t A X R D V : ℝ}
  (ha : Rep s a t) (hb : Rep s b A) (hd : Rep s d X)
  (he : Rep s e R) (hf : Rep s f D) (hg : Rep s g V)
include ha hb hd he hf hg

theorem checked_down {h v : ℕ} (ht : 2*t ≤ 1) (hA : 0 < A) (hV : 0 < V)
    (hc : checkDown a b d e f g h v = true) : Enough t A X R D V := by
  have hw := rep_value hs v
  have hj := rep_value hs h
  have hk : Rep s (frac 3 40) (3/40) := by simpa using rep_frac hs 3 40 (by decide)
  have hl : Rep s (fixed 5 16) (5/16) := by
    simpa using rep_fixed hs (m:=5) (n:=16) (by decide) (by decide)
  have hm : Rep s (frac 4 5) (4/5) := by simpa using rep_frac hs 4 5 (by decide)
  have hq := (one_rep hs).add hj
  have hi := (one_rep hs).sub ((two_rep hs).mul hs ha)
  have hC := (((((hi.mul hs hq).mul hs hq).mul hs hq).mul hs hk).mul hs hb).mul hs hb
  have hY := hl.add (hm.mul hs hb)
  have hB := (hg.mul hs (((((one_rep hs).sub hj).mul hs he).mul hs hb).sub
    (hC.mul hs hY))).sub (hC.mul hs hw)
  unfold checkDown at hc
  simp only [Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨hR,hX⟩,hL⟩,hP⟩ := hc
  refine ⟨hA,hV,Or.inl ⟨ht,(he.positive hs hR).le,5/8,val v,val h,by norm_num,
    by unfold val;positivity,by unfold val;positivity,down_ok hV ?_ ?_ (check_lower hs hB hg hf hP)⟩⟩
  · exact (sub_nonneg.mp ((((((two_rep hs).mul hs hj).mul hs hb).mul hs hb).sub hd).positive hs hX).le)
  exact sub_nonneg.mp ((((hw.mul hs hw).mul hs hg).sub hb).positive hs hL).le

theorem checked_up {r u : ℕ} (ht : 1 ≤ 2*t) (hA : 0 < A) (hV : 0 < V)
    (hc : checkUp a b d e f g r u = true) : Enough t A X R D V := by
  have hr := rep_value hs r
  have hu := rep_value hs u
  have hk : Rep s (fixed 3 16) (3/16) := by
    simpa using rep_fixed hs (m:=3) (n:=16) (by decide) (by decide)
  have hl : Rep s (frac 9 80) (9/80) := by simpa using rep_frac hs 9 80 (by decide)
  have hS := ((two_rep hs).mul hs ha).sub (one_rep hs)
  have h₁ := (hr.mul hs hr).mul hs hr
  have h₂ := (hu.mul hs hu).mul hs hu
  have hG := ((hS.mul hs hk).mul hs (h₁.add h₂)).sub he
  have hZ := ((h₁.mul hs hr).mul hs hr).add (hg.mul hs ((h₂.mul hs hu).mul hs hu))
  have hB := ((((two_rep hs).mul hs he).mul hs hb).sub
    ((hS.mul hs hl).mul hs hZ)).add (hG.mul hs hb)
  unfold checkUp at hc
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true] at hc
  refine ⟨hA,hV,Or.inr ⟨ht,val r,val u,by unfold val;positivity,by unfold val;positivity,
    up_ok (check_lower hs hB (one_rep hs) hf hc.1) ?_⟩⟩
  rcases hc.2 with h|h
  · exact Or.inl (hG.positive hs h).le
  have hh := (two_rep hs).mul hs hb
  exact Or.inr (check_lower hs ((hh.mul hs hB).add (hG.mul hs hd)) hh hf h)

theorem approved {p : Hint} (ht : region t p) (hc : approve a b d e f g p = true) :
    Enough t A X R D V := by
  rw [approve.eq_def,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at hc
  have hA := hb.positive hs hc.1.1
  have hV := hg.positive hs hc.1.2
  cases p with
  | down _ _ => exact checked_down hs ha hb hd he hf hg ht hA hV hc.2
  | up _ _ => exact checked_up hs ha hb hd he hf hg ht hA hV hc.2
end Lag.Pack
