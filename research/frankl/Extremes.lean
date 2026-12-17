import Triple

/-! The repair may be chosen to dominate the entire upper family.
This fixes the opposite endpoint of every charged decrease. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y z : V} {p : V → ℝ}

theorem Boundary.floor (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (d : 0 < p z)
    {i : Views r x} (nz : z ∉ i.val) :
    upperAt r w x i + price r w x y i ≤ massAt r w x i := by
  let e := price r w x y
  let v := massAt r w x
  let u := upperAt r w x
  let a := b.rows.price_ok x y
  have vp j : 0 ≤ v j := sum_nonneg fun k _ => b.mass.pos k
  obtain ⟨f,mf,qf⟩ := a.repair vp
  let g j := max (f j) (u j)
  have m : Mass (traceRow r (kept r x)) g :=
    ⟨fun j => (mf.pos j).trans (le_max_left _ _),
     fun i j t => max_le_max (mf.inc t) (upper_mono b.rows (i := i) (j := j) t)⟩
  have q j : v j - e j ≤ g j ∧ g j ≤ v j + e j := by
    have uv : u j ≤ v j := by
      change upperAt r w x j ≤ pushMass r w (kept r x) j.val
      rw [two_weights w j.property]
      exact le_add_of_nonneg_left (atRow_nonneg b.mass _)
    exact ⟨(qf j).1.trans (le_max_left _ _),max_le (qf j).2
      (uv.trans (le_add_of_nonneg_right (a.pos j)))⟩
  have good := b.positive_law h c hz d m q
  by_contra! bad
  let t (j : Views r x) := (sign z j.val : ℝ)
  have strict : (∑ j, g j * t j) < ∑ j, v j * t j + ∑ j, e j := by
    rw [← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      obtain ⟨l,k⟩ := q j
      unfold t sign
      split <;> simp only [Int.cast_neg,Int.cast_one] <;> linarith only [l,k]
    refine ⟨i,mem_univ _,?_⟩
    have le : u i ≤ g i := le_max_right _ _
    change v i < u i + e i at bad
    simp only [t,sign,nz,ite_false,Int.cast_neg,Int.cast_one]
    linarith only [le,bad]
  change score (traceRow r (kept r x)) g z <
      score (traceRow r (kept r x)) (massAt r w x) z + ∑ i, price r w x y i at strict
  rw [show score _ (massAt r w x) z = _ from push_score r w hz,score_freq r w] at strict
  linarith only [good,strict,price_sum b.mass h.other,b.cap x h.head,
    b.cap y (mem_erase.mp h.other).2,b.cap z (mem_erase.mp hz).2,h.test]

theorem Boundary.tied (b : Boundary r w) (h : ChoiceAt r w x y)
    {i : Views r x} (o : Original r x i) (ny : y ∉ i.val) (u : 0 < upperAt r w x i) :
    lowerAt r w x i = upperAt r w x i := by
  obtain ⟨p,c,z,hz,l,_⟩ := b.direction h.head
  have nz := b.missed h c hz l o ny u
  have k := b.floor h c hz l nz
  rw [show price r w x y i = upperAt r w x i by simp [price,o,ny],
      show massAt r w x i = lowerAt r w x i + upperAt r w x i from
        two_weights w i.property] at k
  exact le_antisymm (b.increasing (subset_insert _ _) (present u)) (by linarith only [k])

theorem Boundary.belongs (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (d : 0 < p z)
    {i : Views r x} (o : ¬Original r x i) (yi : y ∈ i.val) (u : 0 < upperAt r w x i) :
    z ∈ i.val := by
  by_contra nz
  have k := b.floor h c hz d nz
  rw [show price r w x y i = upperAt r w x i by simp [price,o,yi],
      show massAt r w x i = lowerAt r w x i + upperAt r w x i from
        two_weights w i.property, (original_or_zero b.mass i).resolve_left o] at k
  linarith only [k,u]

theorem Boundary.double (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (traceRow r (kept r x)) p) (hz : z ∈ kept r x) (d : 0 < p z)
    (ne : z ≠ y) : ∃ i, r i = (kept r x).erase z := by
  obtain ⟨a,ha⟩ := b.coatom (b.minimal (mem_erase.mp hz).2)
  have xz : x ≠ z := (mem_erase.mp hz).1.symm
  let i : Views r x := ⟨(kept r x).erase z,mem_traces.mpr
    ⟨a,by rw [view,ha,kept,kept,erase_right_comm]⟩⟩
  change Original r x i
  by_contra no
  have eq : insert x i.val = kept r z := by
    change insert x (((ground r).erase x).erase z) = _
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨xz,h.head⟩)]
  have u : 0 < upperAt r w x i := by
    rw [upperAt,eq]
    exact b.positive_coatom (mem_erase.mp hz).2
  exact notMem_erase _ _ (b.belongs h c hz d no (mem_erase.mpr ⟨ne.symm,h.other⟩) u)
end
end Frankl
