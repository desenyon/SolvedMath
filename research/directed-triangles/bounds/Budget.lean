import Joint

/-! Remove the pointwise resource constraint in the small-gap regime
by integral rescaling. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q b : V → ℤ}
  {a m : ℤ}

theorem Admissible.rescale (u : Admissible r p q b m) {t n : ℤ}
    (ht : 0 ≤ t) (hn : t*m ≤ n) :
    Admissible r p q (fun j => t*b j) n := by
  have cmp (j) : t*(m*rise p q j) ≤ n*rise p q j := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (le_max_left _ _)
  refine ⟨(mul_nonneg ht u.1).trans hn,fun j => mul_nonneg ht (u.2.1 j),?_,?_⟩
  · intro j
    rw [mul_left_comm]
    have h := mul_le_mul_of_nonneg_left (u.2.2.1 j) ht
    rw [mul_left_comm t 2] at h
    have := cmp j
    omega
  intro j v e d
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (u.2.2.2 j v e d) ht).trans (cmp j)

theorem Levels.budget [Nonempty V] (h : Levels r p q a) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (f : Reflects r) (u : Admissible r p q b m)
    (hm : 0 < m) (hp : ∀ i, dist p q - a < p i) :
    (∑ j, b j) ≤ m*(dist p q-a) := by
  let s := dist p q - a
  let B := ∑ j, b j
  let t := m*s+1
  have hs : 0 ≤ s := sub_nonneg.mpr (h.weak_gap hr ht)
  have tpos : 0 < t := by have := mul_nonneg hm.le hs;unfold t;omega
  by_contra! lt
  change m*s < B at lt
  have tb : t ≤ B := by unfold t;omega
  have ub := u.rescale tpos.le (mul_le_mul_of_nonneg_right tb hm.le)
  have cap (i) : massOut r (fun j => t*b j) i ≤ B*m*p i := by
    have hi := mul_le_mul_of_nonneg_left (show s+1 ≤ p i by have := hp i;unfold s;omega) hm.le
    rw [mul_add,mul_one] at hi
    have le : t ≤ m*p i := by unfold t;omega
    have sub : massOut r (fun j => t*b j) i ≤ ∑ j, t*b j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ub.2.1 j
    rw [← mul_sum,mul_comm] at sub
    rw [mul_assoc]
    exact sub.trans (mul_le_mul_of_nonneg_left le (tpos.le.trans tb))
  have hi := h.joint hr ht f ub cap
  rw [← mul_sum,mul_comm t,mul_assoc] at hi
  exact (not_le.mpr (mul_lt_mul_of_pos_left
    (show m*s < t by unfold t;omega) (tpos.trans_le tb))) hi

theorem Reflects.half (f : Reflects r) (hr : IsOriented r) (h : Levels r p q a) (x : V) :
    a ≤ 2*p x := by
  have non (i) : 0 ≤ evalRow r (fun j => 2*p j + (-a)*atom x 1 j) i := by
    rw [combine,test,h.out,neg_mul]
    have e : coeff r i x ≤ 2 := by
      by_cases eq : i = x
      · subst i;rw [diag hr];decide
      rw [off eq]
      have := (bounds r i x).2
      omega
    have := mul_le_mul_of_nonneg_left e h.pos.le
    omega
  have := f _ non x
  simp [atom] at this
  omega

end
end Triangle.Strict
