import TwoLaws

/-! Write the two expectations as a single law with prescribed
positive mass on the chosen coordinate. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {p q : V → ℝ}

def onSet (A : Finset V) (p : V → ℝ) (y : V) := if y ∈ A then p y else 0

def blend (r : X → Finset V) (x : V) (p q : V → ℝ) (y : V) :=
  ((if y = x then (1:ℝ) else 0) +
    2 * onSet (ground (lowerRow r x)) q y + 4 * onSet (kept r x) p y) / 7

theorem mask_mean {A B : Finset V} (s : A ⊆ B) (p f : V → ℝ) :
    mean B (onSet A p) f = mean A p f := by
  have e : B.filter (fun y => y ∈ A) = A := by ext; simp [and_iff_right_of_imp (@s _)]
  simp only [mean,onSet,ite_mul,zero_mul,← sum_filter,e]

theorem blend_mean (hx : x ∈ ground r) (p q f : V → ℝ) :
    7 * mean (ground r) (blend r x p q) f = blendValue r x p q f := by
  unfold blendValue
  rw [← mask_mean ((lower_ground r x).trans (erase_subset x (ground r))),
    ← mask_mean (erase_subset x (ground r))]
  have e : (∑ y ∈ ground r, (if y = x then (1:ℝ) else 0)*f y) = f x := by
    simp [ite_mul,hx]
  unfold mean blend
  rw [mul_sum]
  conv => rhs; lhs; lhs; rw [← e]
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem blend_law (hx : x ∈ ground r)
    (c : Common (traceRow r (kept r x)) p) (l : Common (lowerRow r x) q) :
    Law r (blend r x p q) := by
  constructor
  · intro y
    have a : 0 ≤ onSet (ground (lowerRow r x)) q y := by
      unfold onSet
      split
      · exact l.pos y
      exact le_rfl
    have b : 0 ≤ onSet (kept r x) p y := by
      unfold onSet
      split
      · exact c.pos y
      exact le_rfl
    unfold blend
    split <;> linarith only [a,b]
  have m := blend_mean hx p q (fun _ => 1)
  have g := c.norm
  rw [trace_ground (erase_subset _ _)] at g
  simp only [mean,blendValue,mul_one,l.norm,g] at m
  linarith only [m]

structure Pinned (r : X → Finset V) (x : V) (p : V → ℝ) : Prop extends Law r p where
  at_pivot : 7 * p x = 1
  safe : ∀ u, Mass r u →
    3*size u + variation r u x ≤ 7*mean (ground r) p (freq r u)

theorem Least.pinned (b : Least r w) (hx : x ∈ ground r) : ∃ p, Pinned r x p := by
  obtain ⟨p,q,c,l,g⟩ := b.laws hx
  refine ⟨blend r x p q,blend_law hx c l,?_,fun u h => ?_⟩
  · have n : x ∉ ground (lowerRow r x) := fun a => notMem_erase _ _ (lower_ground r x a)
    norm_num [blend,onSet,n,kept]
  rw [blend_mean hx]
  exact g u h
end
end Frankl
