import Components

/-! For each coordinate x we can choose a distinct partner z.
Measure the x-edges whose lower endpoint contains z. Each such
edge contributes its lower weight to the z-frequency of the
cheaper copies on the projection deleting x. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x z : V}

def hits (r : X → Finset V) (x z : V) :=
  (starts r univ x).filter fun i => z ∈ r i

theorem start_val {i : X} (a : i ∈ starts r univ x) : (proj r x i).val = r i := by
  change r i ∩ kept r x = r i
  rw [view,erase_eq_of_notMem (start_iff.mp a).2.1]

theorem hits_bound (b : Rows r w) (x z : V) :
    (∑ i ∈ hits r x z, w i) ≤ freq (P r x) (cheap r w x) z := by
  unfold freq
  apply sum_le_sum_of_injOn (proj r x)
  · intro i hi j hj h
    exact b.table.inj ((start_val (mem_filter.mp hi).1).symm.trans
      ((congrArg Subtype.val h).trans (start_val (mem_filter.mp hj).1)))
  · exact subset_univ _
  · intro i hi
    obtain ⟨a,hz⟩ := mem_filter.mp hi
    have h := start_val a
    have e : z ∈ P r x (proj r x i) := by change z ∈ (proj r x i).val; rwa [h]
    obtain ⟨_,_,j,_,g⟩ := start_iff.mp a
    rw [ite_eq_left e,b.cheap_of_upper _ ⟨j,by rwa [h]⟩,lowerAt,h,b.table.at_present]
  intro i _ _
  split
  · exact cheap_pos b.mass i
  exact le_rfl

theorem partner (b : Least r w) (hx : x ∈ ground r) :
    ∃ z ∈ kept r x, size w - 2*freq r w z + 2*(∑ i ∈ hits r x z, w i) ≤ paired r w x := by
  obtain ⟨q,h⟩ := (b.one_drop hx).1
  have t : Table (P r x) := b.proj_table hx
  obtain ⟨z,hz,e⟩ := h.toLaw.pick _ (h.safe _ (heavy_mass b.rows x)) t
  rw [ground_eq] at hz
  have k := split_score r w hz
  rw [score_freq r w,score_freq (P r x) (cheap r w x)] at k
  refine ⟨z,hz,?_⟩
  change _ ≤ size (cheap r w x)
  linarith only [e,k,hits_bound b.rows x z]
end
end Frankl.Cube
