import LocalRate

/-! Count the directions available at a single lower endpoint.
Union closure realizes every combination of these additions. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] {r : X → Finset V}
    {w : X → ℝ} {D : Finset V} {s : Finset X} {i : X}

def free (r : X → Finset V) (s : Finset X) (D : Finset V) (i : X) :=
  D.filter fun y => i ∈ starts r s y

theorem free_iff {y : V} : y ∈ free r s D i ↔
    y ∈ D ∧ i ∈ s ∧ y ∉ r i ∧ ∃ j ∈ s, r j = insert y (r i) := by
  rw [free,mem_filter,start_iff]

theorem free_sum (r : X → Finset V) (w : X → ℝ) (s : Finset X) (D : Finset V) :
    inside r w s D = ∑ i ∈ s, ((free r s D i).card:ℝ)*w i := by
  have e (x) : ∑ i ∈ starts r s x, w i = ∑ i ∈ s, if i ∈ starts r s x then w i else 0 := by
    rw [← sum_filter]
    have sub : starts r s x ⊆ s := filter_subset _ _
    rw [show s.filter (fun i => i ∈ starts r s x) = starts r s x from by
      ext i;rw [mem_filter,and_iff_right_of_imp (fun h => sub h)]]
  simp only [inside,e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,free]

def Face (r : X → Finset V) (i : X) (T : Finset V) : Prop :=
  Disjoint T (r i) ∧ ∀ A ⊆ T, ∃ j, r j = r i ∪ A

theorem face (t : Table r) (s : Finset X) (D : Finset V) (i : X) :
    Face r i (free r s D i) := by
  refine ⟨disjoint_left.mpr (fun _ h => (free_iff.mp h).2.2.1),?_⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨i,by simp⟩
  | @insert y A _ ih =>
    intro h
    obtain ⟨p,_,hp⟩ := (free_iff.mp (h (mem_insert_self _ _))).2.2.2
    obtain ⟨j,hj⟩ := ih ((subset_insert _ _).trans h)
    obtain ⟨k,hk⟩ := t.join p j
    exact ⟨k,by rw [hk,hp,hj,insert_union,← union_assoc,union_idempotent,union_insert]⟩

theorem Face.strengthen {T : Finset V} (h : Face r i T) (t : Table r) {j}
    (e : r i ⊆ r j) (A : Finset V) (a : A ⊆ T) :
    ∃ k, r k = r j ∪ A := by
  obtain ⟨l,g⟩ := h.2 A a
  obtain ⟨k,o⟩ := t.join j l
  exact ⟨k,by rw [o,g,← union_assoc,union_eq_left.mpr e]⟩

variable [Fintype X] {a : ℝ} {d : ℕ}

theorem wide (b : Least r w) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (ne : D.Nonempty) :
    ∃ i ∈ middle r w, D.card < d * (free r (middle r w) D i).card := by
  obtain ⟨y,hy,m⟩ := exists_max_image _ (freq r w) b.table.has_ground
  have l := inside_need b m sub
  have nd : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have z : 0 ≤ ∑ x ∈ D, rebate r w x := sum_nonneg fun _ _ => atRow_nonneg b.mass _
  have e : (D.card:ℝ) * (∑ i ∈ middle r w, w i) < d * inside r w (middle r w) D := by
    apply (mul_lt_mul_of_pos_left (middle_loss b) nd).trans_le
    linarith only [mul_le_mul_of_nonneg_left (c y hy) nd.le,
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right z).trans l)
        (show 0 ≤ (d:ℝ) by positivity)]
  rw [free_sum,mul_sum,mul_sum] at e
  by_contra! no
  apply e.not_ge
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast no i hi) (b.mass.pos i)
end
end Frankl.Cube
