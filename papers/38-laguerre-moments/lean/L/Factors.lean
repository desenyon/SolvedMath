module
public import L.Half
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Divided

def Good (u x : DR) :=
  |u.v| ≤ 9 ∧ |x.v| ≤ 10 ∧ |u.w| ≤ 4 ∧ |x.w| ≤ 4

def coefC (u x : DR) : DR := ⟨dc u.v x.v,dcD u.v x.v u.w x.w⟩
def coefS (u x : DR) : DR := ⟨ds u.v x.v,dsD u.v x.v u.w x.w⟩
def waveS (u x : DR) : DR := ⟨sine u.v x.v,sineD u.v x.v u.w x.w⟩
def gainJ (u x : DR) : DR := ⟨alpha u.v x.v,alphaD u.v x.v u.w x.w⟩

theorem good_tri {u x : DR} (h : Good u x) : SmallTri u 0 0 x := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp [SmallTri]
  exact ⟨by linarith,by linarith,by linarith,hd,hc⟩

theorem back_zero (u x : DR) : backD u 0 0 x = delta u.w 0 0 x.w := by simp [backD]

theorem extractC (u x : DR) : (abc u 0 0 x false 0).2.1 = coefC u x := by
  unfold abc
  rw [back_zero]
  rfl

theorem extractS (u x : DR) :
    (abc u 0 0 x true 0).1 = waveS u x ∧ (abc u 0 0 x true 0).2.1 = coefS u x := by
  unfold abc
  rw [back_zero]
  exact ⟨rfl,rfl⟩

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs

theorem dd_factors {a b : DB} {u x : DR} (ha : Dual s a u) (hb : Dual s b x)
    (h : Good u x) :
    Dual s (dd a b false 0 12).2 (coefC u x) ∧
    Dual s (dd a b true 0 12).1 (waveS u x) ∧
    Dual s (dd a b true 0 12).2 (coefS u x) := by
  rw [←extractC,←(extractS u x).1,←(extractS u x).2]
  exact ⟨(dd_spec hs ha hb false (good_tri h) 0 12 rfl).2,dd_spec hs ha hb true (good_tri h) 0 12 rfl⟩

theorem j_rep {a b : DB} {u x : DR} (ha : Dual s a u) (hb : Dual s b x)
    (h : Good u x) : Dual s (jetJ a b) (gainJ u x) := by
  obtain ⟨hc,_,hd⟩ := dd_factors hs ha hb h
  exact hd.div hs hc

theorem one_rep : Rep s (num 1) 1 := by simpa using rep_num hs 1
theorem two_rep : Rep s (num 2) 2 := by simpa using rep_num hs 2

theorem mer_rep {a b : Box} {u x : ℝ} (ha : Rep s a u) (hb : Rep s b x)
    (hu : |u| ≤ 9) (hx : |x| ≤ 10) : Rep s (mer a b) (rho u x) := by
  have hc := j_rep hs (show Dual s ⟨a,num 1⟩ ⟨u,1⟩ from ⟨ha,one_rep hs⟩)
    (Dual.fix hs hb) ⟨hu,hx,by norm_num,by norm_num⟩
  have hd := j_rep hs (Dual.fix hs ha) (show Dual s ⟨b,num 2⟩ ⟨x,2⟩ from ⟨hb,two_rep hs⟩)
    ⟨hu,hx,by norm_num,by norm_num⟩
  exact (rep_neg hs hd.2).div hs (hc.1.add (((two_rep hs).mul hs ha).mul hs hc.2))

end Lag.Pack
