module
public import M.Tangent
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals

@[expose] public section
noncomputable section
namespace Modulus
open Finset Real Set

theorem scale_weight {x : ℝ} (hx : 0 < x) : (1+rate x)*weight x=x := by
  rw [weight,mul_left_comm,rate_times hx,mul_one]

variable {I : Type} [Fintype I]

theorem balance [Nonempty I] (W : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ W i j) (hw : ∀ i, 1 < ∑ j, W i j) :
    ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ∑ j, W i j * weight (x j) = x i := by
  let s := fun i => ∑ j, W i j
  obtain ⟨l,_,hl⟩ := exists_min_image univ s univ_nonempty
  obtain ⟨u,_,hu⟩ := exists_max_image univ s univ_nonempty
  let a := scale (s l - 1)
  let b := s u
  have hmin : 0 < s l - 1 := sub_pos.mpr (hw l)
  have ha : 0 < a := scale_pos hmin
  have hwa : s l * weight a = a := by
    have e := scale_weight ha
    rw [show rate a = s l - 1 from rate_scale hmin,add_sub_cancel] at e
    exact e
  have hab : a ≤ b := by
    have h : 0 < s l := by linarith
    exact (hwa.symm.trans_le (mul_le_of_le_one_right h.le (weight_lt ha).le)).trans
      (hu l (mem_univ _))
  let _ : Fact (a ≤ b) := ⟨hab⟩
  let T := fun (v : I → Icc a b) (i : I) => ∑ j, W i j * weight (v j)
  have rangeT (v : I → Icc a b) (i : I) : T v i ∈ Icc a b := by
    constructor
    · calc
        a = s l * weight a := hwa.symm
        _ ≤ s i * weight a := mul_le_mul_of_nonneg_right (hl _ (mem_univ i)) (weight_pos ha).le
        _ ≤ T v i := by
          unfold s T
          rw [sum_mul]
          exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (weight_mono ha (ha.trans_le (v j).property.1) (v j).property.1) (hn i j)
    · exact le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right (hn i j)
        (weight_lt (ha.trans_le (v j).property.1)).le) (hu i (mem_univ _))
  let F : (I → Icc a b) →o (I → Icc a b) :=
    { toFun := fun v i => ⟨T v i,rangeT v i⟩
      monotone' := by
        intro v w h i
        show T v i ≤ T w i
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (weight_mono (ha.trans_le (v j).property.1) (ha.trans_le (w j).property.1) (h j))
          (hn i j) }
  let z := F.lfp
  exact ⟨fun i => (z i).val,fun i => ha.trans_le (z i).property.1,
    fun i => congrArg Subtype.val (congrFun F.map_lfp i)⟩

theorem lower_pair {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (h : r^2 ≤ x*y) : 2*lower r ≤ lower x+lower y := by
  have hl := log_le_log (pow_pos hr 2) h
  rw [log_pow,log_mul hx.ne' hy.ne'] at hl
  push_cast at hl
  have hp := scale_pos hr
  have hs : 0 ≤ slope (scale r) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tilt_pos hp).le)
      (sub_pos.mpr (tilt_lt hp)).le) (cost_pos hp).le
  have he := tangent hp hx
  have hf := tangent hp hy
  rw [rate_scale hr] at he hf
  change 2*ordinate (scale r) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl hs]

end Modulus
