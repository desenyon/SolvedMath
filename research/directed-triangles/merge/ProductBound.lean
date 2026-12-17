import Heavy

/-! Quadratic lower bounds for the weight of all arcs from L to U,
even after capping the contribution per source. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ}

def cappedSum (r : V → V → Prop) (p : V → ℤ) (x y : V) (b d : ℤ) :=
  ∑ i ∈ incoming r x, p i * min b (d*loadU r p y i)

def crossProduct (r : V → V → Prop) (p : V → ℤ) (x y : V) :=
  ∑ i ∈ incoming r x, p i * loadU r p y i

theorem cap_le {b d : ℤ} (hp : ∀ i, 0 ≤ p i) :
    cappedSum r p x y b d ≤ d * crossProduct r p x y := by
  unfold cappedSum crossProduct
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i)

theorem Single.capped (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    let b := excessL r p a x
    b*(b+1) ≤ 4*cappedSum r p x y b 3 := by
  refine threshold_sum (incoming r x) p (fun i => 3*loadU r p y i) (h.excess_pos k l).le
    (fun i _ => ?_) (fun _ z _ => h.tail_three k l z)
  have : 0 ≤ loadU r p y i := sum_nonneg fun j _ => (l.left j).le
  omega

theorem Single.capped_strong (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (heavy : weight p (incoming r x) < 3*weight p (allReceive r x y)) :
    let b := excessL r p a x
    b*(b+1) ≤ 4*cappedSum r p x y b 1 := by
  simp only [cappedSum,one_mul]
  refine threshold_sum (incoming r x) p (loadU r p y) (h.excess_pos k l).le
    (fun _ _ => sum_nonneg fun i _ => (l.left i).le) ?_
  intro b hb _
  have m : 0 ≤ weight p (above (incoming r x) (loadU r p y) b) :=
    sum_nonneg fun i _ => (l.left i).le
  exact (h.tail_one k l hb).resolve_right (by omega)

theorem Single.product_lower (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    excessL r p a x * (excessL r p a x + 1) ≤ 12*crossProduct r p x y := by
  have u := h.capped k l
  have v := cap_le (r := r) (x := x) (y := y) (d := 3) (b := excessL r p a x)
    (fun i => (l.left i).le)
  omega

theorem Single.product_strong (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (heavy : weight p (incoming r x) < 3*weight p (allReceive r x y)) :
    excessL r p a x * (excessL r p a x + 1) ≤ 4*crossProduct r p x y := by
  have u := h.capped_strong k l heavy
  have v := cap_le (r := r) (x := x) (y := y) (d := 1) (b := excessL r p a x)
    (fun i => (l.left i).le)
  omega

end
end Triangle.Strict
