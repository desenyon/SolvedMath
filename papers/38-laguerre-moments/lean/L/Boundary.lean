module
public import L.Descent
public import L.Summit
@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

theorem axis_range {a : ℝ} (ha : 0 < a) : absc a 0 ∈ Ioo 0 1 := by
  have hp := axis_increasing ha
  simp only [absc_zero] at hp
  refine ⟨hp,?_⟩
  rw [absc,sinc_zero,mul_one,div_lt_one (gap_axis ha.ne'),gap,cos_zero]
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr ha.ne')
  linarith [cosh_sub_sinh a]

theorem radius_exists {s : ℝ} (hs : s ∈ Ioo 0 4) :
    ∃ a : ℝ, 0 < a ∧ summit a = s := by
  obtain ⟨r,hr,h⟩ := summit_small hs.1
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' hr.le summit_ct.continuousOn
    (show s ∈ Icc (summit r) (summit 0) from ⟨h.le,by rw [summit_zero];exact hs.2.le⟩)
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,e⟩
  intro he
  rw [←he,summit_zero] at e
  exact hs.2.ne e.symm

def width (s : ℝ) := if h : s ∈ Ioo 0 4 then (radius_exists h).choose else 0
def boundary (s : ℝ) := absc (width s) 0
def ceiling (p : ℝ) := summit (meridian p 0)

theorem width_pos {s : ℝ} (hs : s ∈ Ioo 0 4) : 0 < width s := by
  rw [width,dite_eq_left hs]
  exact (radius_exists hs).choose_spec.1

theorem width_val {s : ℝ} (hs : s ∈ Ioo 0 4) : summit (width s) = s := by
  rw [width,dite_eq_left hs]
  exact (radius_exists hs).choose_spec.2

theorem boundary_mem {s : ℝ} (hs : s ∈ Ioo 0 4) : boundary s ∈ Ioo 0 1 :=
  axis_range (width_pos hs)

theorem meridian_abs {p : ℝ} (hp : p ∈ Ioo (-1) 1) :
    absc |meridian p 0| 0 = |p| := by
  have h := meridian_eq hp (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
  rcases le_total 0 (meridian p 0) with hm|hm
  · have hh := axis_increasing.monotone hm
    simp only [absc_zero,h] at hh
    rw [abs_of_nonneg hm,h,abs_of_nonneg hh]
  have hh := axis_increasing.monotone hm
  simp only [absc_zero,h] at hh
  rw [abs_of_nonpos hm,absc_neg,h,abs_of_nonpos hh]

theorem ceiling_abs (p : ℝ) : ceiling p = summit |meridian p 0| := by
  unfold ceiling
  rcases le_total 0 (meridian p 0) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,summit_neg]

theorem within_boundary {s p : ℝ} (hs : s ∈ Ioo 0 4) (hp : p ∈ Ioo (-1) 1) :
    p ∈ Ioo (-boundary s) (boundary s) ↔ s < ceiling p := by
  rw [mem_Ioo,←abs_lt,ceiling_abs]
  have h := summit_dec.lt_iff_gt (show width s ∈ Ici (0:ℝ) from (width_pos hs).le)
    (show |meridian p 0| ∈ Ici (0:ℝ) from abs_nonneg _)
  rw [width_val hs] at h
  rw [boundary,←meridian_abs hp,axis_increasing.lt_iff_lt]
  exact h.symm

theorem boundary_closed {s p : ℝ} (hs : s ∈ Ioo 0 4) (hp : p ∈ Ioo (-1) 1) :
    p ∈ Icc (-boundary s) (boundary s) ↔ s ≤ ceiling p := by
  rw [mem_Icc,←abs_le,ceiling_abs]
  have h := summit_dec.le_iff_ge (show width s ∈ Ici (0:ℝ) from (width_pos hs).le)
    (show |meridian p 0| ∈ Ici (0:ℝ) from abs_nonneg _)
  rw [width_val hs] at h
  rw [boundary,←meridian_abs hp,axis_increasing.le_iff_le]
  exact h.symm

theorem boundary_subset {s : ℝ} (hs : s ∈ Ioo 0 4) :
    Icc (-boundary s) (boundary s) ⊆ Ioo (-1) 1 :=
  fun _ h => ⟨(neg_lt_neg (boundary_mem hs).2).trans_le h.1,h.2.trans_lt (boundary_mem hs).2⟩
end Lag
