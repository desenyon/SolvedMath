module
public import M.Basic
@[expose] public section
noncomputable section
namespace Spectral
set_option maxHeartbeats 1800000

theorem d_pos {a x v : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hv : 0 ≤ v) : 0 < D a x v := by
  unfold D P c
  norm_num
  positivity

theorem d_mono {a b x u v : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (huv : u ≤ v) :
    D a x u ≤ D b x v := by
  unfold D P c
  linarith only [mul_le_mul_of_nonneg_left hab hx,huv,mul_le_mul_of_nonneg_left huv hx]

theorem liftND {a b x u v w R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1/3) (hx : 0 < x) (hu : 0 ≤ u) (huv : u ≤ v) (hw : 0 ≤ w)
    (hn : R*D a x u ≤ N a x u) :
    R*(D b x v+c*w) ≤ N b x v+c*(1+x)*w := by
  have dp := d_pos ha hx hu
  have hl : R ≤ 1+x := by
    apply le_of_mul_le_mul_right _ dp
    refine hn.trans ?_
    have e : (1+x)*D a x u-N a x u = 2*x*(2*u+x^2+x) := by unfold D P N;ring
    exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ 2*x*(2*u+x^2+x)))
  have hv : R*D a x v ≤ N a x v := by
    apply le_of_mul_le_mul_right _ dp
    have g : 0 ≤ 2-c-2*a*c+(3*c-2)*x := by unfold c;linarith
    have e : N a x v*D a x u-N a x u*D a x v =
        2*x^2*(2-c-2*a*c+(3*c-2)*x)*(v-u) := by unfold D P N;ring
    have f := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*x^2) g) (sub_nonneg.mpr huv)
    linarith only [e,f,mul_le_mul_of_nonneg_right hn (d_pos ha hx (hu.trans huv)).le]
  have he := mul_le_mul_of_nonneg_right hl (show 0 ≤ c*(x*(b-a)+w) from
    mul_nonneg (by unfold c;norm_num) (add_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hab)) hw))
  unfold D P N at hv ⊢
  linarith only [he,hv]

theorem gap_lift {m x u T Z A Q B τ : ℝ} (hh : 0 < h T Z) (hx : x ≤ 1)
    (hd : 0 ≤ D (b Z) x u) (hq : 0 ≤ Q)
    (le : 2*h T Z*(B-τ) ≤ 2*h T Z-m*P (b Z) m-D (b Z) x u)
    (hg : 0 ≤ gap m x u T Z A Q) :
    ((Q*(B-τ)-A)*(1-x))*D (b Z) x u ≤ N (b Z) x u := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*h T Z by positivity)
  unfold gap at hg
  linarith only [hg,mul_le_mul_of_nonneg_left le
    (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hx)) hd)]
end Spectral
