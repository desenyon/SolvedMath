import Direction

/-! At equality the projection law avoids every positive paired row
whose trace misses the chosen element. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y z : V} {p : V → ℝ}

theorem Boundary.positive_law (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (d : 0 < p z)
    {g} (m : Mass (traceRow r (kept r x)) g)
    (q : ∀ i, massAt r w x i - price r w x y i ≤ g i ∧
      g i ≤ massAt r w x i + price r w x y i) :
    0 ≤ score (traceRow r (kept r x)) g z := by
  by_contra! bad
  apply (c.safe g m).not_gt
  rw [trace_ground (erase_subset _ _)]
  apply sum_neg'
  · intro a ha
    apply mul_nonpos_of_nonneg_of_nonpos (c.pos _)
    have l := score_bound (traceRow r (kept r x)) q a
    rw [show score _ (massAt r w x) a = _ from push_score r w ha,score_freq r w] at l
    linarith only [l,price_sum b.mass h.other,b.cap x h.head,b.cap y (mem_erase.mp h.other).2,
      b.cap a (mem_erase.mp ha).2,h.test]
  exact ⟨z,hz,mul_neg_of_pos_of_neg d bad⟩

theorem Boundary.missed (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (d : 0 < p z)
    {i : Views r x} (o : Original r x i) (ny : y ∉ i.val)
    (u : 0 < upperAt r w x i) : z ∉ i.val := by
  intro zi
  let L (j : Views r x) := univ.filter (fun k : Views r x => k.val ⊆ j.val)
  have hj j : j ∈ L j := mem_filter.mpr ⟨mem_univ _,Subset.refl _⟩
  have ne j : (L j).Nonempty := ⟨j,hj j⟩
  let a := b.rows.price_ok x y
  let e := price r w x y
  let v := massAt r w x
  let f k := max 0 (v k - e k)
  let g j := (L j).sup' (ne j) f
  have sub j : f j ≤ g j := le_sup' f (hj j)
  have m : Mass (traceRow r (kept r x)) g := by
    refine ⟨fun j => (le_max_left _ _).trans (sub j),?_⟩
    intro j k s
    exact sup'_le _ _ fun l hl => le_sup' f (show l ∈ L k from
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2.trans s⟩)
  have vp j : 0 ≤ v j := sum_nonneg fun k _ => b.mass.pos k
  have q j : v j - e j ≤ g j ∧ g j ≤ v j + e j := by
    refine ⟨(le_max_right _ _).trans (sub j),sup'_le _ _ ?_⟩
    intro k hk
    have t : v k ≤ v j + e k + e j := a.cover (show k.val ⊆ j.val from (mem_filter.mp hk).2)
    exact max_le (add_nonneg (vp j) (a.pos j)) (by linarith only [t])
  have small : g i ≤ v i := by
    refine sup'_le _ _ ?_
    intro j hji
    have le : v j ≤ v i := by
      by_contra! drop
      exact (b.rows.charge j i (mem_filter.mp hji).2 drop).2.2.2 o
    exact max_le (vp i) ((sub_le_self _ (a.pos j)).trans le)
  have good := b.positive_law h c hz d m q
  let t (j : Views r x) := (sign z j.val : ℝ)
  have strict : (∑ j, g j * t j) < ∑ j, v j * t j + ∑ j, e j := by
    rw [← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      obtain ⟨l,k⟩ := q j
      unfold t sign
      split <;> simp only [Int.cast_neg,Int.cast_one] <;> linarith only [l,k]
    refine ⟨i,mem_univ _,?_⟩
    have pos : 0 < e i := by simpa [e,price,o,ny] using u
    simp only [t,sign,zi,ite_true,Int.cast_one,mul_one]
    exact small.trans_lt (lt_add_of_pos_right _ pos)
  change score (traceRow r (kept r x)) g z <
      score (traceRow r (kept r x)) (massAt r w x) z + ∑ i, price r w x y i at strict
  rw [show score _ (massAt r w x) z = _ from push_score r w hz,score_freq r w] at strict
  linarith only [good,strict,price_sum b.mass h.other,b.cap x h.head,
    b.cap y (mem_erase.mp h.other).2,b.cap z (mem_erase.mp hz).2,h.test]
end
end Frankl
