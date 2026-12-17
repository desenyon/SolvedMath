import Descent.Bundle

/-! Apply weighted Seymour in reverse within each group.
The external contribution to its columns is nonnegative. The sum of
those contributions vanishes, so they all vanish separately. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W} {q : V → ℤ}

structure Loads (r : V → V → Prop) (d : ℕ) (T : Finset V) (g : V → W)
    (s : W → W → Prop) (S : Finset W) (q : V → ℤ) (Q : ℤ) : Prop
    extends Bundle r d T g s S where
  charges : Charges r T q
  volume : ∀ i ∈ S, ∑ x ∈ part g T i, q x = Q
  positive : 0 < Q

theorem Wheel.sum_entry (h : Wheel s S) (hi : i ∈ S) : ∑ j ∈ S, entry s i j = 0 := by
  classical
  have e : S.filter (fun u => u ∈ neutral s i) = absent s S i := by
    ext u
    exact (mem_filter.trans (and_congr_right fun _ => ⟨neutral_swap,neutral_swap⟩)).trans
      mem_absent.symm
  have f : S.filter (s i) = rightRows s S i := by ext;simp
  simp only [entry,mark,blank,sum_sub_distrib,← sum_filter,e,f,sum_const,
    h.equal_parts hi,sub_self]

namespace Projection
variable (h : Projection r d T g s S)
include h

theorem nonnegative (hc : Charges r T q) (hi : i ∈ S) :
    0 ≤ ∑ j ∈ S, (∑ x ∈ part g T j, q x) * entry s j i := by
  obtain ⟨v,hv,he⟩ := reverse_witness (q := q) h.core.hr h.core.ht (h.onto i hi)
    (fun x hx => hc.pos x (mem_part.mp hx).1)
  rw [h.internal_columns q hc.column hi v hv] at he
  exact neg_nonpos.mp he

end Projection

namespace Bundle
variable (h : Bundle r d T g s S)
include h

theorem uniform (hc : Charges r T q) :
    ∃ Q, Loads r d T g s S q Q := by
  let f := fun i => ∑ x ∈ part g T i, q x
  have he : ∑ i ∈ S, ∑ j ∈ S, f j * entry s j i = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← mul_sum,h.wheel.sum_entry hj,mul_zero]
  have heven : EvenColumns s S f := by
    intro i hi
    have e : ∑ j ∈ S, f j * entry s j i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j hj => h.nonnegative hc hj)).mp he i hi
    simp only [entry,mark,blank,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      ← sum_filter,sub_eq_zero] at e
    exact e
  obtain ⟨v,hv⟩ := h.core.balanced.nonempty
  have hg := h.group v hv
  refine ⟨f (g v),h,hc,fun _ hi => h.wheel.uniform heven hi hg,?_⟩
  exact sum_pos (fun x hx => hc.pos x (mem_part.mp hx).1) (h.onto _ hg)

theorem load : ∃ q Q, Loads r d T g s S q Q := by
  obtain ⟨q,hq⟩ := h.core.balanced.positive
  exact ⟨q,h.uniform hq⟩

end Bundle
end
end Triangle
