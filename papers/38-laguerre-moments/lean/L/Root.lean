module
public import L.Altitude
@[expose] public section
noncomputable section
namespace Lag
open Real Filter Topology
open Set hiding pi

abbrev spanAt (s : ℝ) := Icc (-boundary s) (boundary s)
abbrev coreAt (s : ℝ) := Ioo (-boundary s) (boundary s)

theorem core_open (s : ℝ) : IsOpen (coreAt s) := isOpen_Ioo

theorem core_sub (s : ℝ) : coreAt s ⊆ spanAt s := Ioo_subset_Icc_self

theorem theta_exists {s p : ℝ} (hs : s ∈ Ioo 0 4) (hp : p ∈ spanAt s) :
    ∃ b ∈ Icc 0 π, altitude p b = s := by
  have ht := boundary_subset hs hp
  exact intermediate_value_Icc' pi_pos.le (altitude_ct ht)
    (show s ∈ Icc (altitude p π) (altitude p 0) by
      rw [altitude_pi,altitude_zero]
      exact ⟨hs.1.le,(boundary_closed hs ht).mp hp⟩)

def theta (s p : ℝ) :=
  if h : s ∈ Ioo 0 4 ∧ p ∈ spanAt s then (theta_exists h.1 h.2).choose else 0

def endpoint (s p : ℝ) := rim p (theta s p)

variable {s p : ℝ} (hs : s ∈ Ioo 0 4)
include hs

theorem theta_spec (hp : p ∈ spanAt s) :
    theta s p ∈ Icc 0 π ∧ altitude p (theta s p) = s := by
  rw [theta,dite_eq_left ⟨hs,hp⟩]
  exact (theta_exists hs hp).choose_spec

theorem theta_lt (hp : p ∈ spanAt s) : theta s p < π := by
  obtain ⟨h,e⟩ := theta_spec hs hp
  exact lt_of_le_of_ne h.2 fun he => by rw [he,altitude_pi] at e;exact hs.1.ne e

theorem theta_mem (hp : p ∈ coreAt s) : theta s p ∈ Ioo 0 π := by
  have hc := core_sub s hp
  obtain ⟨h,e⟩ := theta_spec hs hc
  refine ⟨lt_of_le_of_ne h.1 ?_,theta_lt hs hc⟩
  intro he
  rw [←he,altitude_zero] at e
  exact ((within_boundary hs (boundary_subset hs hc)).mp hp).ne e.symm

theorem theta_end (hp : p ∈ spanAt s) (hn : p ∉ coreAt s) : theta s p = 0 := by
  have h := boundary_subset hs hp
  have he : s = ceiling p := le_antisymm ((boundary_closed hs h).mp hp)
    (le_of_not_gt (mt (within_boundary hs h).mpr hn))
  obtain ⟨hm,ht⟩ := theta_spec hs hp
  exact (altitude_dec h).injOn hm (left_mem_Icc.mpr pi_pos.le)
    (by rw [ht,he,altitude_zero])

theorem theta_ct : ContinuousOn (theta s) (spanAt s) := by
  intro p hp
  have ht := boundary_subset hs hp
  obtain ⟨hb,he⟩ := theta_spec hs hp
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases lt_or_ge x 0 with hh|hh
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hh.trans_le (theta_spec hs hq).1.1
    have hm : x ∈ Icc 0 π := ⟨hh,hx.le.trans hb.2⟩
    have hl : s < altitude p x := by rw [←he];exact altitude_dec ht hm hb hx
    have hu := (altitude_at ht hm).continuousWithinAt (s:=spanAt s)
    filter_upwards [self_mem_nhdsWithin,hu.eventually (lt_mem_nhds hl)] with q hq hq'
    obtain ⟨hm',he'⟩ := theta_spec hs hq
    exact ((altitude_dec (boundary_subset hs hq)).lt_iff_gt hm' hm).mp (he'.trans_lt hq')
  · intro x hx
    rcases lt_or_ge π x with hh|hh
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (theta_spec hs hq).1.2.trans_lt hh
    have hm : x ∈ Icc 0 π := ⟨hb.1.trans hx.le,hh⟩
    have hl : altitude p x < s := by rw [←he];exact altitude_dec ht hb hm hx
    have hu := (altitude_at ht hm).continuousWithinAt (s:=spanAt s)
    filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds hl)] with q hq hq'
    obtain ⟨hm',he'⟩ := theta_spec hs hq
    exact ((altitude_dec (boundary_subset hs hq)).lt_iff_gt hm hm').mp
      (lt_of_lt_of_eq hq' he'.symm)

theorem root_eq (hp : p ∈ coreAt s) : surface p (endpoint s p) = ↑s := by
  have h := core_sub s hp
  have ht := theta_mem hs hp
  have he := (theta_spec hs h).2
  rw [altitude,ite_eq_right ht.1.ne'] at he
  rw [endpoint,rim_eq (boundary_subset hs h) ht,he]

end Lag
