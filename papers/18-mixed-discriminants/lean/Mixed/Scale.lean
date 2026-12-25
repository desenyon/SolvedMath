module
public import Mixed.Row

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset

variable {I : Type*} [DecidableEq I] {a : I → ℝ} {s : Finset I}

def slope (f : ℕ → ℝ) (k : ℕ) := k * (f k - f (k-1))

theorem slope_step (f : ℕ → ℝ) (k : ℕ) :
    slope f (k+1) = slope (fun j => f (j+1)) k + f (k+1) - f k := by
  by_cases h : k = 0
  · simp [h,slope]
  simp only [slope,Nat.add_sub_cancel,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  push_cast
  ring

theorem dilate (a : I → ℝ) (s : Finset I) (f : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => avg (law (fun j => x*a j) s) f)
      (avg (law (fun j => t*a j) s) (slope f) / t) t := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg_one,slope]; exact hasDerivAt_const t _
  | @insert i s hi ih =>
    let p := law (fun j => t*a j) s
    have e : avg p (fun k => slope f (k+1)) =
        avg p (slope (fun j => f (j+1))) + avg p (fun k => f (k+1)) - avg p f := by
      simp_rw [slope_step,avg_sub,avg_add]
    simp only [split _ hi]
    have h := (hasDerivAt_id' t).mul_const (a i)
    convert (((h.const_sub 1).mul (ih f)).add (h.mul (ih fun k => f (k+1)))) using 1
    unfold p at e
    rw [e]
    field_simp
    ring

theorem scale (ha : UnitRow a) (s : Finset I) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    value a s + log u ≤ value (fun j => u*a j) s := by
  let f (t : ℝ) := value (fun j => t*a j) s - log t
  let d (t : ℝ) := (∑ i ∈ s, drop (fun j => t*a j) s i) / t - t⁻¹
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := by
    unfold d
    rw [drop_sum]
    exact (dilate a s g ht).sub (hasDerivAt_log ht.ne')
  have hm : AntitoneOn f (Set.Icc u 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
    · exact fun t ht => (hd t (hu.trans_le ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (hu.trans_le (interior_subset ht).1)).hasDerivWithinAt
    · intro t ht
      obtain ⟨h₁,h₂⟩ := interior_subset ht
      have hx : UnitRow (fun j => t*a j) := fun j =>
        ⟨mul_nonneg (hu.trans_le h₁).le (ha j).1,
          (mul_le_of_le_one_left (ha j).1 h₂).trans (ha j).2⟩
      unfold d
      rw [sub_nonpos,← one_div]
      exact div_le_div_of_nonneg_right (drop_cap hx _) (hu.trans_le h₁).le
  have h := hm (Set.left_mem_Icc.mpr hu') (Set.right_mem_Icc.mpr hu') hu'
  simpa [f,le_sub_iff_add_le] using h

end Mixed
