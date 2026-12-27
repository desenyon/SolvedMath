module
public import L.Stroke
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology MeasureTheory

def paint (n : ℕ) (s p x : ℝ) := value n s p (wire s p x)
def dragTerm (n : ℕ) (s p x : ℝ) := paint n s p x * speed s p x
def slide (n : ℕ) (s p x : ℝ) := paint n s p x * paramSpeed s p x
def paintX (L : FieldZ) (n : ℕ) (s p x : ℝ) :=
  speed s p x * side n s p (wire s p x) + tiltD s p (wire s p x) *
    stroke L s p x * factorD n s p (wire s p x)
def slideX (L : FieldZ) (n : ℕ) (s p x : ℝ) :=
  paintX L n s p x * paramSpeed s p x + paint n s p x * crossed s p x
def dragP (L : FieldZ) (n : ℕ) (s p x : ℝ) :=
  slideX L n s p x - (p:ℂ)^n * ink L s p x

namespace Film
variable {L : FieldZ} (h : Film L) {s p x : ℝ} (hs : s ∈ Ioo 0 4) (n : ℕ)
include h hs

theorem paint_ct :
    ContinuousOn (Function.uncurry (paint n s)) (fullPanel s) ∧
    ContinuousOn (Function.uncurry (dragTerm n s)) (fullPanel s) := by
  have hc : ContinuousOn (Function.uncurry (paint n s)) (fullPanel s) := by
    intro y hy
    have hf := ((h.valid hs hy.1 hy.2).ct hs n).1
    exact hf.comp_continuousWithinAt (f:=fun q : ℝ × ℝ => (q.1,wire s q.1 q.2))
      (continuousWithinAt_fst.prodMk ((wire_ct hs).1 y hy))
  exact ⟨hc,hc.mul (wire_ct hs).2⟩

theorem slide_ct :
    ContinuousOn (Function.uncurry (slide n s)) (panel s) ∧
    ContinuousOn (Function.uncurry (slideX L n s)) (panel s) ∧
    ContinuousOn (Function.uncurry (dragP L n s)) (panel s) := by
  have hp := (h.paint_ct hs n).1.mono (panel_sub s)
  obtain ⟨hr,hc⟩ := paramSpeed_ct hs
  have hx : ContinuousOn (Function.uncurry (paintX L n s)) (panel s) := by
    intro y hy
    obtain ⟨_,ha,hb,hd⟩ := (h.valid hs (core_sub s hy.1) hy.2).ct hs n
    have hz := ((wire_ct hs).1.mono (panel_sub s)) y hy
    have ht := (continuous_fst.continuousWithinAt.prodMk hz)
    have hv := ((wire_ct hs).2.mono (panel_sub s)) y hy
    exact (hv.mul (ha.comp_continuousWithinAt (f:=fun q : ℝ × ℝ => (q.1,wire s q.1 q.2)) ht)).add
      (((hb.comp_continuousWithinAt (f:=fun q : ℝ × ℝ => (q.1,wire s q.1 q.2)) ht).mul ((h.strokes hs).1 y hy)).mul
        (hd.comp_continuousWithinAt (f:=fun q : ℝ × ℝ => (q.1,wire s q.1 q.2)) ht))
  have hi : ContinuousOn (Function.uncurry (slideX L n s)) (panel s) :=
    (hx.mul hr).add (hp.mul hc)
  exact ⟨hp.mul hr,hi,hi.sub (((continuous_ofReal.comp continuous_fst).pow n).continuousOn.mul
    (h.strokes hs).2)⟩

theorem drag_rate (hp : p ∈ coreAt s) (hx : x ∈ Ioo 0 (Real.pi/2)) :
    HasDerivAt (slide n s p) (slideX L n s p x) x ∧
    HasDerivAt (fun q => dragTerm n s q x) (dragP L n s p x) p := by
  obtain ⟨hi,hl,he⟩ := h.stroke_eq hs hp hx
  have hr := (h.valid hs (core_sub s hp) (Ioo_subset_Icc_self hx)).right
  have hv : HasDerivAt (paint n s p) (paintX L n s p x) x := by
    have hd := value_rate hs (hasDerivAt_const x p) (wire_x s p x) hi hl n hr
    rw [ofReal_zero,sub_zero,mul_div_assoc,he] at hd
    exact hd
  refine ⟨hv.mul (paramSpeed_x s p x),?_⟩
  obtain ⟨hw,hj⟩ := wire_p hs hp x
  have hd := (value_rate hs (hasDerivAt_id' p) hw hi hl n hr).mul hj
  rw [ofReal_one] at hd
  convert hd using 1 <;> try rfl
  rw [dragP,slideX,paintX,←h.stroke_ink hs n hp (Ioo_subset_Icc_self hx),←he,paint]
  ring
end Film
end Lag
