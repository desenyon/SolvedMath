module
public import L.Peak
@[expose] public section
noncomputable section
namespace Lag.Wide
open Complex Set Cert Filter Topology
open scoped ComplexConjugate

theorem minus_shape (a b l j r : ℝ) :
    Lift.shape (-a) b l j r = conj (Lift.shape a b l j r) := by
  have he : Lift.residual (-a) b l j r = Lift.residual a b l j r := by
    unfold Lift.residual
    rw [neg_sq]
  rw [Lift.shape,Lift.shape,he,map_mul]
  congr 1
  · unfold pitch
    simp [map_ofNat]
    ring
  simp

theorem minus_mark {b l : ℝ} {z : CR} {f : ℝ → ℂ} (h : MarkC b l z f) :
    MarkC b l (raise (sb (-1) 0) z) (fun y => conj (f y)) := by
  have he : conj (point b l z) = point b l (raise (sb (-1) 0) z) := by
    apply Complex.ext <;> simp [point,raise,sb]
  have hd : conj (speedZ b l z) = speedZ b l (raise (sb (-1) 0) z) := by
    apply Complex.ext <;> simp [speedZ,raise,sb]; ring
  refine ⟨by simp only [h.1,he],?_⟩
  rw [←hd]
  exact (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt b h.2

def wideRule (p b t : ℝ) :=
  appraisal 1 (b^2) t 0 (p/8) (5/4+5/2*t*(1-t))
    (peakJet p (b^2) t (dJet p b) (qJet p b) (cosD (b^2)) (sinD (b^2)))

theorem reflect {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 Real.pi)
    (ha : 3 < meridian p b) (h : ∀ t ∈ Icc (0:ℝ) 1, wideRule p b t) :
    PointRule p b (5/4) ∧ PointRule (-p) b (5/4) := by
  have hm (l : ℝ) : fabric (-p) l =ᶠ[𝓝 b] (fun y => conj (fabric p l y)) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with y hy
    rw [fabric,fabric,meridian_neg hp (Ioo_subset_Icc_self hy),neg_sq,minus_shape]
  have hq (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) := h (l^2) ⟨sq_nonneg _,pow_le_one₀ hl.1 hl.2⟩
  constructor
  · intro l hl
    have hs := peak_mark hp hb ha hl
    have eq (z : CR) : raise (sb 1 0) z = z := by
      apply Cx.ext <;> apply D.ext <;> simp [raise,sb]
    refine appraisal.prove (z:=peakJet p (b^2) (l^2) (dJet p b) (qJet p b) (cosD (b^2)) (sinD (b^2))) (a:=1) (m:=p/8) (r:=0) (by ring) ?_ ?_
    · rw [eq];exact hs
    rw [one_pow];exact hq l hl
  intro l hl
  have hs := (minus_mark (peak_mark hp hb ha hl)).congr (hm l).symm
  refine appraisal.prove (m:=p/8) (by ring) hs ?_
  rw [neg_sq,one_pow]
  exact hq l hl

theorem use_wide (h : ∀ p ∈ Ioo (-1) 1, ∀ b ∈ Ioo 0 Real.pi, 3 < meridian p b →
    ∀ t ∈ Icc (0:ℝ) 1, wideRule p b t)
    (p : ℝ) (hp : p ∈ Ioo (-1) 1) (b : ℝ) (hb : b ∈ Ioo 0 Real.pi)
    (ha : 3 < |meridian p b|) : ∃ v, PointRule p b v := by
  refine ⟨5/4,?_⟩
  rcases lt_abs.mp ha with hu|hu
  · exact (reflect hp hb hu (h p hp b hb hu)).1
  have hv : 3 < meridian (-p) b := by rw [meridian_neg hp (Ioo_subset_Icc_self hb)];linarith
  simpa using (reflect (neg_open hp) hb hv (h _ (neg_open hp) b hb hv)).2
end Lag.Wide
