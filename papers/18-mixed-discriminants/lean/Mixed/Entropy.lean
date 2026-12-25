module
public import Mixed.Factor

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset

theorem entropy_cubic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2/(2*y) - (x-y)^3/(6*y^2) ≤ x * (log x - log y) - (x-y) := by
  let d (z : ℝ) := log z - log y - (z-y)/y + (z-y)^2/(2*y^2)
  let f (z : ℝ) := z * (log z - log y) - (z-y) - ((z-y)^2/(2*y) - (z-y)^3/(6*y^2))
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt d ((z-y)^2/(z*y^2)) z := by
    have h := (hasDerivAt_id' z).sub_const y
    convert (((hasDerivAt_log hz.ne').sub_const (log y)).sub
      (h.div_const y)).add ((h.pow 2).div_const (2*y^2)) using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn d (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => (z-y)^2/(z*y^2))
      (convex_Ioi _)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      have : 0 < z := interior_subset hz
      positivity
  have hf (z : ℝ) (hz : 0 < z) : HasDerivAt f (d z) z := by
    have h := (hasDerivAt_id' z).sub_const y
    convert ((((hasDerivAt_id' z).mul ((hasDerivAt_log hz.ne').sub_const (log y))).sub h).sub
      (((h.pow 2).div_const (2*y)).sub ((h.pow 3).div_const (6*y^2)))) using 1
    norm_num [d]
    field_simp
    ring
  have hdy : d y = 0 := by simp [d]
  have hfy : f y = 0 := by simp [f]
  suffices f y ≤ f x by rw [hfy] at this; exact sub_nonneg.mp this
  rcases le_total x y with hxy|hxy
  · have h : AntitoneOn f (Set.Icc x y) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
      · exact fun z hz => (hf z (hx.trans_le hz.1)).continuousAt.continuousWithinAt
      · exact fun z hz => (hf z (hx.trans_le (interior_subset hz).1)).hasDerivWithinAt
      · intro z hz
        rw [← hdy]
        exact hm (hx.trans_le (interior_subset hz).1) hy (interior_subset hz).2
    exact h (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  · have h : MonotoneOn f (Set.Ici y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici _)
      · exact fun z hz => (hf z (hy.trans_le hz)).continuousAt.continuousWithinAt
      · exact fun z hz => (hf z (hy.trans_le (interior_subset hz))).hasDerivWithinAt
      · intro z hz
        rw [← hdy]
        exact hm hy (hy.trans_le (interior_subset hz)) (interior_subset hz)
    exact h le_rfl hxy hxy

end Mixed
