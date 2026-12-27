module
public import M.Suffix

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv
variable {I : Type} [Fintype I] [LinearOrder I]

theorem exposure_perm (e : Perm I) (y : I → ℝ) :
    exposure (fun k => y (e k)) = exposure y := by
  unfold exposure
  apply mean_perm (Equiv.mulLeft e) (fun τ => ∑ k, y (τ k) * Real.log (mass y τ k))

theorem exposure_transfer {y z : I → ℝ} {j k : I} (_d : j ≠ k)
    (hz : ∀ i, 0 ≤ z i) (hjk : z j + z k = y j + y k)
    (hj : y j ≤ z j) (hk : y k ≤ z j)
    (he : ∀ i, i ≠ j → i ≠ k → z i = y i) :
    exposure y ≤ exposure z := by
  have hx : z k ≤ y j := by linarith
  by_cases h : z j = z k
  · have hh : z = y := by
      funext i
      by_cases e : i = j
      · subst i; linarith
      by_cases f : i = k
      · subst i; linarith
      exact he i e f
    rw [hh]
  have hd : 0 < z j - z k := sub_pos.mpr (lt_of_le_of_ne (hx.trans hj) (Ne.symm h))
  let a := (y j-z k)/(z j-z k)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx) hd.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have hmul : a * (z j-z k) = y j-z k := div_mul_cancel₀ _ hd.ne'
  have eq (i : I) : y i = a * z i + (1-a) * z (swap j k i) := by
    by_cases e : i = j
    · subst i; rw [swap_apply_left]; linarith
    by_cases f : i = k
    · subst i; rw [swap_apply_right]; linarith
    rw [swap_apply_of_ne_of_ne e f,he i e f]
    ring
  have ht := exposure_convex hz (fun i => hz (swap j k i)) ha hb (by ring) eq
  rw [exposure_perm] at ht
  linarith

theorem transfer_one {y : I → ℝ} {j k : I} {p : ℝ} (d : j ≠ k)
    (hy : ∀ i, 0 ≤ y i) (hj : y j ≤ p) (hk : y k ≤ p) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ exposure y ≤ exposure z ∧
      (∑ i, z i) = ∑ i, y i ∧
      z j = min p (y j + y k) ∧
      (∀ i, i ≠ j → z i ≤ y i) ∧
      (∀ i, i ≠ j → i ≠ k → z i = y i) := by
  let q := min p (y j + y k)
  let z := fun i => if i = j then q else if i = k then y j + y k - q else y i
  have ej : z j = q := by simp [z]
  have ek : z k = y j + y k - q := by simp [z,d.symm]
  have lo : y j ≤ q := le_min hj (le_add_of_nonneg_right (hy _))
  have lk : y k ≤ q := le_min hk (le_add_of_nonneg_left (hy _))
  have hi : q ≤ y j + y k := min_le_right _ _
  have he (i : I) (e : i ≠ j) (f : i ≠ k) : z i = y i := by simp [z,e,f]
  have hz (i : I) : 0 ≤ z i := by
    by_cases e : i = j
    · rw [e,ej]; exact (hy j).trans lo
    by_cases f : i = k
    · rw [f,ek]; exact sub_nonneg.mpr hi
    rw [he i e f]; apply hy
  refine ⟨z,hz,exposure_transfer d hz (by rw [ej,ek]; ring) (ej.symm ▸ lo)
    (by rw [ej]; exact lk) he,?_,ej,?_,he⟩
  · have hes : ∑ i, (z i + z (swap j k i)) = ∑ i, (y i + y (swap j k i)) := by
      apply sum_congr rfl
      intro i _
      by_cases e : i = j
      · rw [e,swap_apply_left,ej,ek]; ring
      by_cases f : i = k
      · rw [f,swap_apply_right,ej,ek]; ring
      rw [swap_apply_of_ne_of_ne e f,he i e f]
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (swap j k) z,
      Equiv.sum_comp (swap j k) y] at hes
    linarith
  · intro i e
    by_cases f : i = k
    · rw [f,ek]; linarith
    exact (he i e f).le

theorem fill (s : Finset I) {y : I → ℝ} {j : I} {p : ℝ}
    (hj : j ∉ s) (hy : ∀ i, 0 ≤ y i) (hp : y j ≤ p)
    (hs : ∀ k ∈ s, y k ≤ p) (ht : p ≤ y j + ∑ k ∈ s, y k) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ exposure y ≤ exposure z ∧
      (∑ i, z i) = ∑ i, y i ∧ z j = p ∧
      (∀ i, i ≠ j → z i ≤ y i) ∧
      (∀ i, i ≠ j → i ∉ s → z i = y i) := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    simp only [sum_empty,add_zero] at ht
    exact ⟨y,hy,le_rfl,rfl,le_antisymm hp ht,fun _ _ => le_rfl,fun _ _ _ => rfl⟩
  | @insert k s hk ih =>
    rw [mem_insert,not_or] at hj
    rw [sum_insert hk] at ht
    obtain ⟨z,hz,he,hm,ej,hb,ef⟩ :=
      transfer_one hj.1 hy hp (hs k (mem_insert_self _ _))
    have hf (i : I) (hi : i ∈ s) : z i = y i :=
      ef i (ne_of_mem_of_not_mem hi hj.2) (ne_of_mem_of_not_mem hi hk)
    have ht' : p ≤ z j + ∑ i ∈ s, z i := by
      rw [ej,sum_congr rfl hf]
      rcases min_choice p (y j + y k) with h|h
      · rw [h]; exact le_add_of_nonneg_right (sum_nonneg fun i _ => hy i)
      · rw [h]; linarith
    obtain ⟨w,hw,hwz,hsw,ew,hw',hwf⟩ :=
      ih hj.2 hz (ej.trans_le (min_le_left _ _))
        (fun i hi => (hf i hi).trans_le (hs i (mem_insert_of_mem hi))) ht'
    refine ⟨w,hw,he.trans hwz,hsw.trans hm,ew,fun i hi => (hw' i hi).trans (hb i hi),?_⟩
    intro i e h
    rw [mem_insert,not_or] at h
    exact (hwf i e h.2).trans (ef i e h.1)

end Modulus
