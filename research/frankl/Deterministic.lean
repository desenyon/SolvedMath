import Normalized

/-! A deterministic law whenever adjoining one element is always possible. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {x : V}

def atom (x : V) (y : V) : ℝ := if y = x then 1 else 0

theorem atom_mean {A : Finset V} (h : x ∈ A) (f : V → ℝ) : mean A (atom x) f = f x := by
  simp [mean,atom,ite_mul,h]

theorem Table.adjoin (t : Table r) (h : ∀ i, ∃ j, r j = insert x (r i)) :
    Common r (atom x) := by
  classical
  obtain ⟨a,_,_⟩ := t.live
  obtain ⟨u,hu⟩ := h a
  have hx : x ∈ ground r := row_sub r u (by rw [hu];exact mem_insert_self _ _)
  refine ⟨⟨fun y => by unfold atom;split <;> norm_num,by simp [atom,hx]⟩,?_⟩
  intro w b
  change 0 ≤ mean _ (atom x) (score r w)
  rw [atom_mean hx]
  let H := univ.filter (fun i => x ∈ r i)
  let N := univ.filter (fun i => x ∉ r i)
  choose f e using h
  have inj : Set.InjOn f N := by
    intro i hi j hj k
    have q := congrArg (fun l => (r l).erase x) k
    apply t.inj
    simpa only [e,erase_insert (mem_filter.mp hi).2,erase_insert (mem_filter.mp hj).2] using q
  have sub : N.image f ⊆ H := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [H,e]
  have le : (∑ i ∈ N, w i) ≤ ∑ i ∈ H, w i := by
    calc
      _ ≤ ∑ i ∈ N, w (f i) := sum_le_sum fun i _ => b.inc (by rw [e]; exact subset_insert _ _)
      _ = ∑ j ∈ N.image f, w j := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => b.pos i
  simpa [score,sign,mul_ite,sum_ite,H,N] using sub_nonneg.mpr le
end
end Frankl
