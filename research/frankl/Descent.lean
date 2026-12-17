import Everywhere

/-! Either the simultaneous bound holds for this table or there is
a failure of the half-frequency claim on strictly fewer coordinates. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {p : V → ℝ}

theorem variation_le (b : Mass r w) (x : V) : variation r w x ≤ freq r w x := by
  rw [← sum_upperAt]
  apply sum_le_sum
  intro i _
  unfold pairGap
  split
  · exact sub_le_self _ (le_min (atRow_nonneg b _) (atRow_nonneg b _))
  exact atRow_nonneg b _

theorem Common.anchor (c : Common r p) (hx : x ∈ ground r) :
    ∃ q, Anchored r x q := by
  let q (y : V) := ((if y = x then (1:ℝ) else 0) + 6*p y) / 7
  have e (f : V → ℝ) :
      7 * mean (ground r) q f = f x + 6 * mean (ground r) p f := by
    have t : (∑ y ∈ ground r, (if y = x then (1:ℝ) else 0)*f y) = f x := by
      simp [ite_mul,hx]
    unfold mean q
    conv => rhs; lhs; rw [← t]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  refine ⟨q,⟨?_,?_⟩,?_,?_⟩
  · intro y
    unfold q
    split <;> linarith only [c.pos y]
  · have m := e (fun _ => 1)
    simp only [mean,mul_one,c.norm] at m
    linarith only [m]
  · simp only [q,ite_true]
    linarith only [c.pos x]
  intro u h
  rw [e]
  have d := c.safe _ h
  simp only [score_freq,mul_sub,sum_sub_distrib,mul_left_comm (p _) 2,
    ← sum_mul,c.norm,one_mul,← mul_sum] at d
  unfold mean
  linarith only [d,variation_le h x]

def NoSmaller (V : Type) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ m, Defeat V m → n ≤ m

theorem Table.through_first (t : Table r) (sm : NoSmaller V (ground r).card) :
    ∃ p, Everywhere r p := by
  by_cases g : ∀ u, Mass r u → ∃ y ∈ ground r, 0 ≤ score r u y
  · have ne : ∃ u, Mass r u := ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ => le_rfl⟩
    obtain ⟨p,hp,d,k⟩ := (mass_tests r).distribution (ground r) ne g
    have c : Common r p := ⟨⟨hp,d⟩,k⟩
    exact t.average (fun _ hx => c.anchor hx)
  push Not at g
  obtain ⟨u,h,k⟩ := g
  exact (show Least r u from ⟨⟨t,h,k⟩,sm⟩).everywhere

theorem Table.descent (t : Table r) (bad : ¬∃ p, Everywhere r p) :
    ∃ m < (ground r).card, Defeat V m := by
  have d := mt t.through_first bad
  unfold NoSmaller at d
  push Not at d
  obtain ⟨m,h,e⟩ := d
  exact ⟨m,e,h⟩
end
end Frankl
