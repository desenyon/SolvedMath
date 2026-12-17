import Contrast

/-! Discount predecessors of a single vertex. Every successor gains
at least one unit, since some predecessor cannot also send to it.
The vertex itself is unaffected. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}

def discount (r : V → V → Prop) (j v : V) := ∑ u ∈ incoming r j, entry r v u

theorem discount_self (hr : IsOriented r) (j : V) : discount r j j = 0 :=
  sum_eq_zero fun _ hu => entry_rev hr (mem_incoming.mp hu)

theorem discount_out (hr : IsOriented r) (ht : ¬HasTriangle r) (h : Reflects r)
    {j v : V} (e : r j v) : discount r j v ≤ -1 := by
  obtain ⟨u,uj,un⟩ := h.private_in hr e
  have hu := mem_incoming.mpr uj
  have lt : discount r j v < ∑ _ ∈ incoming r j, (0 : ℤ) := by
    apply sum_lt_sum
    · exact fun i hi => entry_le_zero (fun k => ht ⟨i,j,v,mem_incoming.mp hi,e,k⟩)
    refine ⟨u,hu,?_⟩
    have k := neutral_swap ((two_steps hr ht uj e).resolve_left un)
    rw [entry_minus.mpr k]
    decide
  rw [sum_const_zero] at lt
  omega

theorem discount_le (r : V → V → Prop) (j v : V) :
    discount r j v ≤ ((incoming r j).card : ℤ) := by
  have k : discount r j v ≤ ∑ _ ∈ incoming r j, (1 : ℤ) :=
    sum_le_sum fun i _ => (entry_limits r v i).2
  simpa using k

theorem discount_witness [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (p : V → ℤ) (j : V) (n b : ℤ) (hb : 0 ≤ b) (hp : ∀ u, b ≤ n*p u) :
    ∃ v, n * score r v p ≤ b * discount r j v := by
  classical
  let f := fun u => ∑ x ∈ incoming r j, atom x (-1) u
  let w := (fun u => n*p u) + fun u => b*f u
  have nn (u) : 0 ≤ w u := by
    have := hp u
    simp only [w,Pi.add_apply,f,atom,sum_ite_eq']
    split <;> omega
  obtain ⟨v,hv⟩ := (ordinary hr ht w nn).witness hr
  unfold w f at hv
  rw [score_add,score_scale,score_scale,score_sum_atoms,mul_neg] at hv
  exact ⟨v,by unfold discount;omega⟩

end
end Triangle.Strict
