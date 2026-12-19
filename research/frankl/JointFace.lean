import Simultaneous

/-! Both conclusions hold in a single component. Even after paying
only for directions whose designated partner is blocked, one component
beats the threshold for weight per vertex. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {d : ℕ} {g : V → V} {D : Finset V}

def cost (r : X → Finset V) (w : X → ℝ) (g : V → V) (D : Finset V) (i : X) :=
  ((available r g D i).card:ℝ) * w i

theorem cost_le (b : Least r w) (h : Partners r w g)
    (sub : D ⊆ ground r) (i : X) :
    (∑ j ∈ component r (middle r w) D i, cost r w g D j) ≤
    inside r w (component r (middle r w) D i) D := by
  rw [free_sum]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (b.mass.pos j)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,e⟩ := mem_filter.mp hx
  have p := (mem_middle.mp (mem_filter.mp hj).1).1
  have k := blocked_mid b.toFailure (sub a) (h x (sub a)).1 e p
  refine mem_filter.mpr ⟨a,?_⟩
  rw [← component_fiber,← class_starts (component_stable _ _ _) a]
  exact mem_filter.mpr ⟨k,(component_eq (mem_filter.mp hj).2).symm⟩

theorem winning (b : Least r w) (h : Partners r w g) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (ne : D.Nonempty) :
    ∃ i ∈ middle r w, (D.card:ℝ)*(∑ j ∈ component r (middle r w) D i, w j) <
      (d:ℝ)*(∑ j ∈ component r (middle r w) D i, cost r w g D j) := by
  have p : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have l : (D.card:ℝ)*(∑ i ∈ middle r w, w i) <
      (d:ℝ)*(∑ i ∈ middle r w, cost r w g D i) := by
    simpa [cost] using total_available b h c sub (fun _ => 1) (by simp) (by simpa using p)
  let f := component r (middle r w) D
  have a : ∀ i ∈ middle r w, f i ∈ (middle r w).image f := fun _ e => mem_image_of_mem _ e
  rw [← sum_fiberwise_of_maps_to a w,← sum_fiberwise_of_maps_to a (cost r w g D),
    mul_sum,mul_sum] at l
  by_contra! no
  apply l.not_ge
  apply sum_le_sum
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  unfold f
  rw [component_fiber]
  exact no i hi

theorem joint_face (b : Least r w) (h : Partners r w g) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (ne : D.Nonempty) :
    ∃ j ∈ middle r w, 4^D.card < (component r (middle r w) D j).card^d ∧
      D.card < d * (available r g D j).card ∧ Face r j (available r g D j) ∧
      Disjoint ((available r g D j).image g) (r j ∪ free r univ D j) := by
  obtain ⟨i,_,a⟩ := winning b h c sub ne
  let s := component r (middle r w) D i
  have l : 4^D.card < s.card^d := by
    by_contra! no
    have v : s.card^d ≤ 2^(2*D.card) := by rw [pow_mul];exact no
    have m := inside_rate b.table.inj b.mass D v
    push_cast at m
    have e := mul_le_mul_of_nonneg_left (cost_le b h sub i) (Nat.cast_nonneg (α := ℝ) d)
    unfold s at m
    linarith only [e,m,a]
  have e : ∃ j ∈ s, D.card < d * (available r g D j).card := by
    by_contra! no
    apply a.not_ge
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [cost,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast no j hj) (b.mass.pos j)
  obtain ⟨j,hj,v⟩ := e
  obtain ⟨k,p⟩ := mem_filter.mp hj
  refine ⟨j,k,?_,v,available_face b.table g D j⟩
  rw [← component_eq p]
  exact l
end
end Frankl.Cube
