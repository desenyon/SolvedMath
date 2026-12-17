import Paths

/-! Compare the two level vectors using the score of the
second-neighborhood theorem. Retain the contribution of any one
specified coordinate to the gap in the estimate. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q : V → ℤ} {a : ℤ}

def rise (p q : V → ℤ) (x : V) := max 0 (q x-p x)
def dist (p q : V → ℤ) := ∑ x, rise p q x

open scoped Classical in
def price (r : V → V → Prop) (u v : V) : ℤ :=
  3 * mark r u v + if u = v then 1 else 0

theorem linear_entry (hr : IsOriented r) (v u : V) :
    3 * entry r v u = 2*coeff r v u + coeff (rev r) v u := by
  rw [transpose r v u]
  by_cases e : v = u
  · subst u
    rw [entry_diag hr,diag hr]
    decide
  rw [off e,off (Ne.symm e)]
  by_cases f : r v u
  · rw [entry_one.mpr f,marked.mpr f,missed.mpr (hr.asymmetric f)]
    decide
  rw [missed.mpr f]
  by_cases g : r u v
  · rw [entry_rev hr g,marked.mpr g]
    decide
  rw [missed.mpr g,entry_minus.mpr (mem_neutral.mpr ⟨Ne.symm e,f,g⟩)]
  decide

theorem triple_score (hr : IsOriented r) (v : V) (p : V → ℤ) :
    3 * score r v p = 2 * evalRow r p v + evalRow (rev r) p v := by
  classical
  have e : score r v p = ∑ u, entry r v u * p u := by
    simp only [entry,mark,blank,sub_mul,ite_mul,one_mul,zero_mul,
      sum_sub_distrib,← sum_filter]
    have k : univ.filter (r v) = firstNeighbors r v := by ext;simp
    simp [k,score,neutral]
  rw [e]
  unfold evalRow
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun u _ => by rw [← mul_assoc,linear_entry hr];ring

theorem Levels.difference (h : Levels r p q a) (hr : IsOriented r) (v : V) :
    3 * (score r v p - (a-dist p q)) =
      ∑ u, (3 * rise p q u - price r u v * (q u - p u)) := by
  have k : ∑ u, price r u v * (q u - p u) =
      evalRow (rev r) q v - evalRow (rev r) p v := by
    have eq : ∑ u, (q u-p u) = 0 := by rw [sum_sub_distrib,h.same,sub_self]
    unfold evalRow
    rw [← sum_sub_distrib]
    calc
      _ = (∑ u, price r u v * (q u - p u)) - ∑ u, (q u-p u) := by rw [eq,sub_zero]
      _ = _ := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        rw [transpose r v u]
        change _ = (price r u v - 1)*q u - (price r u v - 1)*p u
        ring
  rw [sum_sub_distrib,k,h.incoming,← mul_sum]
  have l := triple_score hr v p
  rw [h.out] at l
  unfold dist
  omega

omit [Fintype V] in
theorem gap_nonneg (hr : IsOriented r) (u v : V) (p q : V → ℤ) :
    0 ≤ 3 * rise p q u - price r u v * (q u - p u) := by
  by_cases e : u = v
  · subst u
    simp only [price,missed.mpr (hr.loopless _),ite_true,rise]
    omega
  simp only [price,ite_eq_right e,add_zero,rise]
  by_cases h : r u v
  · rw [marked.mpr h];omega
  rw [missed.mpr h];omega

theorem Levels.estimate (h : Levels r p q a) (hr : IsOriented r) (j v : V) :
    3 * rise p q j - price r j v * (q j - p j) ≤ 3 * (score r v p - (a-dist p q)) := by
  rw [h.difference hr]
  exact single_le_sum (fun i _ => gap_nonneg hr i v p q) (mem_univ j)

end
end Triangle.Strict
