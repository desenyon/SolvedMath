module
public import L.Axis
@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

theorem meridian_exists {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π) :
    ∃ a, absc a b = p := by
  obtain ⟨r,hr,h⟩ := far_point hp
  obtain ⟨a,_,he⟩ := intermediate_value_Icc (neg_le_self hr.le)
    (absc_ct_a hb).continuousOn (show p ∈ Icc (absc (-r) b) (absc r b)
      from ⟨(h b).1.le,(h b).2.le⟩)
  exact ⟨a,he⟩

def meridian (p b : ℝ) := if h : p ∈ Ioo (-1:ℝ) 1 ∧ b ∈ Icc 0 π then
    (meridian_exists h.1 h.2).choose else 0

theorem meridian_eq {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π) :
    absc (meridian p b) b = p := by
  rw [meridian,dite_eq_left ⟨hp,hb⟩]
  exact (meridian_exists hp hb).choose_spec

theorem meridian_unique {p a b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π)
    (he : absc a b = p) : meridian p b = a :=
  (absc_mono hb).injective ((meridian_eq hp hb).trans he.symm)

@[simp] theorem meridian_zero (b : ℝ) : meridian 0 b = 0 := by
  by_cases h : b ∈ Icc 0 π
  · exact meridian_unique ⟨by norm_num,by norm_num⟩ h (absc_zero b)
  simp [meridian,h]

theorem neg_open {p : ℝ} (hp : p ∈ Ioo (-1) 1) : -p ∈ Ioo (-1) 1 :=
  ⟨neg_lt_neg hp.2,by linarith [hp.1]⟩

theorem meridian_neg {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π) :
    meridian (-p) b = -meridian p b :=
  meridian_unique (neg_open hp) hb (by rw [absc_neg,meridian_eq hp hb])

theorem meridian_mono {b : ℝ} (hb : b ∈ Icc 0 π) :
    StrictMonoOn (fun p => meridian p b) (Ioo (-1) 1) := by
  intro p hp q hq hpq
  exact (absc_mono hb).lt_iff_lt.mp (by rw [meridian_eq hp hb,meridian_eq hq hb];exact hpq)

theorem meridian_ct {p : ℝ} (hp : p ∈ Ioo (-1) 1) : ContinuousOn (meridian p) (Icc 0 π) := by
  intro b hb
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h : absc x b < p := (absc_mono hb hx).trans_eq (meridian_eq hp hb)
    filter_upwards [self_mem_nhdsWithin,
      ((absc_ct_b x b).continuousWithinAt.eventually (gt_mem_nhds h))] with u hu he
    exact (absc_mono hu).lt_iff_lt.mp (he.trans_eq (meridian_eq hp hu).symm)
  · intro x hx
    have h : p < absc x b := (meridian_eq hp hb).symm.trans_lt (absc_mono hb hx)
    filter_upwards [self_mem_nhdsWithin,
      ((absc_ct_b x b).continuousWithinAt.eventually (lt_mem_nhds h))] with u hu he
    exact (absc_mono hu).lt_iff_lt.mp ((meridian_eq hp hu).trans_lt he)

theorem meridian_at {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Icc 0 π) :
    ContinuousAt (fun q => meridian q b) p := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h : absc x b < p := (absc_mono hb hx).trans_eq (meridian_eq hp hb)
    filter_upwards [Ioo_mem_nhds hp.1 hp.2,lt_mem_nhds h] with q hq he
    exact (absc_mono hb).lt_iff_lt.mp (he.trans_eq (meridian_eq hq hb).symm)
  · intro x hx
    have h : p < absc x b := (meridian_eq hp hb).symm.trans_lt (absc_mono hb hx)
    filter_upwards [Ioo_mem_nhds hp.1 hp.2,gt_mem_nhds h] with q hq he
    exact (absc_mono hb).lt_iff_lt.mp ((meridian_eq hq hb).trans_lt he)

end Lag
