import FiniteTests

/-! If the bound is attained by real weights, each fixed law is
also tight for unit weights. This gives an inequality on lower sets. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {p : V → ℝ} {x : V}

theorem Boundary.mean_exact (b : Boundary r w) (l : Law r p) :
    7 * mean (ground r) p (freq r w) = 3 * size w := by
  rw [mean,mul_sum]
  have e : (∑ a ∈ ground r, p a * (3*size w)) = 3*size w := by
    rw [← sum_mul,l.norm,one_mul]
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,b.regular hi]

theorem Boundary.unit (b : Boundary r w) (l : Law r p)
    (safe : ∀ u, Mass r u → 3*size u ≤ 7 * mean (ground r) p (freq r u)) :
    7 * mean (ground r) p (countIn r univ) = 3 * (univ : Finset X).card := by
  let d := atRow r w ∅
  let v (i : X) := w i - d
  have k : 0 < d := b.empty_pos
  have m : Mass r v := ⟨fun i => sub_nonneg.mpr (b.rows.empty_le i),
    fun _ _ h => sub_le_sub (b.mass.inc h) le_rfl⟩
  have e : w = layer v (mark univ) d := by
    funext i
    simp [layer,mark,v]
  have up : UpperRows r univ := fun _ _ _ _ => mem_univ _
  have a := b.mean_exact l
  rw [e,layer_size,layer_mean,mark_size,mark_freq] at a
  have h := safe _ (marked_mass up)
  rw [mark_size,mark_freq] at h
  refine le_antisymm ?_ h
  apply le_of_mul_le_mul_left _ k
  linarith only [a,safe v m]

theorem Boundary.one_unit (b : Boundary r w) (a : Anchored r x p) :
    7 * mean (ground r) p (countIn r univ) = 3 * (univ : Finset X).card :=
  b.unit a.toLaw (fun u h => (le_add_of_nonneg_right (variation_nonneg r u x)).trans (a.safe u h))

theorem Boundary.all_unit (b : Boundary r w) (a : Everywhere r p) :
    7 * mean (ground r) p (countIn r univ) = 3 * (univ : Finset X).card := by
  apply b.unit a.toLaw
  intro u h
  have n : 0 < ((ground r).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr b.table.has_ground)
  have g : 0 ≤ totalGap r u := sum_nonneg fun y _ => variation_nonneg _ _ _
  apply le_of_mul_le_mul_left _ n
  linarith only [a.margin u h,g]

theorem complementary (r : X → Finset V) (p : V → ℝ) (s : Finset X) :
    mean (ground r) p (countIn r univ) =
      mean (ground r) p (countIn r s) + mean (ground r) p (countIn r (univ \ s)) ∧
    ((univ : Finset X).card:ℝ) = (s.card:ℝ) + ((univ \ s).card:ℝ) := by
  have e : mark (univ : Finset X) = layer (mark s) (mark (univ \ s)) 1 := by
    funext i
    by_cases h : i ∈ s <;> simp [mark,layer,h]
  constructor
  · rw [← mark_freq,e,layer_mean,mark_freq,mark_freq,one_mul]
  rw [← mark_size,e,layer_size,mark_size,mark_size,one_mul]

theorem Boundary.lower_side (b : Boundary r w) (a : Anchored r x p)
    {s : Finset X} (h : UpperRows r s) :
    7 * mean (ground r) p (countIn r (univ \ s)) + entries r s x ≤ 3 * ((univ \ s).card:ℝ) := by
  obtain ⟨e,k⟩ := complementary r p s
  linarith only [e,k,b.one_unit a,a.upper b.table h]

theorem Boundary.lower_total (b : Boundary r w) (a : Everywhere r p)
    {s : Finset X} (h : UpperRows r s) :
    7*((ground r).card:ℝ) * mean (ground r) p (countIn r (univ \ s)) +
      (∑ y ∈ ground r, entries r s y) ≤ ((ground r).card:ℝ) * (3 * ((univ \ s).card:ℝ)) := by
  obtain ⟨e,k⟩ := complementary r p s
  have eq := b.all_unit a
  rw [e,k] at eq
  linarith only [congrArg (fun t : ℝ => (ground r).card*t) eq,a.upper b.table h]
end
end Frankl
