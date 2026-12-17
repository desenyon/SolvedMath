import Layers

/-! All quantities in the margin are linear on the cone of increasing
nonnegative mass functions. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {u v : X → ℝ} {x : V} {d : ℝ}

theorem layer_size (u v : X → ℝ) (d : ℝ) :
    size (layer u v d) = size u + d * size v := by
  simp only [size,layer,sum_add_distrib,mul_sum]

theorem layer_at (r : X → Finset V) (u v : X → ℝ) (d : ℝ) (S : Finset V) :
    atRow r (layer u v d) S = atRow r u S + d * atRow r v S := by
  rw [atRow,atRow,atRow,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [layer]

theorem layer_freq (r : X → Finset V) (u v : X → ℝ) (d : ℝ) (x : V) :
    freq r (layer u v d) x = freq r u x + d * freq r v x := by
  rw [freq,freq,freq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [layer]

theorem layer_mean (r : X → Finset V) (p : V → ℝ) (u v : X → ℝ) (d : ℝ) :
    mean (ground r) p (freq r (layer u v d)) =
      mean (ground r) p (freq r u) + d * mean (ground r) p (freq r v) := by
  simp only [mean,layer_freq,mul_add,mul_left_comm (p _) d,sum_add_distrib,← mul_sum]

theorem Rows.cheap_of_upper (a : Rows r u) (i : Views r x)
    (h : ∃ j, r j = insert x i.val) :
    cheap r u x i = lowerAt r u x i :=
  min_eq_left (a.increasing (subset_insert _ _) h)

theorem cheap_of_absent (a : Mass r u) (i : Views r x)
    (h : ¬∃ j, r j = insert x i.val) : cheap r u x i = 0 := by
  have q : upperAt r u x i = 0 :=
    le_antisymm (le_of_not_gt fun k => h (present k)) (atRow_nonneg a _)
  rw [cheap,q,lowerAt,min_eq_right (atRow_nonneg a _)]

theorem Table.layer_variation (t : Table r) (a : Mass r u) (b : Mass r v)
    (k : 0 ≤ d) (x : V) :
    variation r (layer u v d) x = variation r u x + d * variation r v x := by
  rw [variation,variation,variation,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have c := a.add_layer b k
  have e : cheap r (layer u v d) x i = cheap r u x i + d * cheap r v x i := by
    by_cases h : ∃ j, r j = insert x i.val
    · rw [Rows.cheap_of_upper ⟨t,c⟩ i h,Rows.cheap_of_upper ⟨t,a⟩ i h,
        Rows.cheap_of_upper ⟨t,b⟩ i h]
      exact layer_at _ _ _ _ _
    rw [cheap_of_absent c i h,cheap_of_absent a i h,cheap_of_absent b i h,mul_zero,add_zero]
  by_cases h : Original r x i
  · simp only [pairGap,h,ite_true,e,upperAt,layer_at]
    ring
  simp [pairGap,h]

theorem Table.layer_total (t : Table r) (a : Mass r u) (b : Mass r v) (k : 0 ≤ d) :
    totalGap r (layer u v d) = totalGap r u + d * totalGap r v := by
  simp only [totalGap,t.layer_variation a b k,sum_add_distrib,mul_sum]
end
end Frankl
