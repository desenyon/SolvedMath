import Overlap
/-! Select a coordinate of high overlap from the common law on
the projection. Recover original two-coordinate frequencies exactly. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ}
    {x y : V} {p : V → ℝ}

theorem Common.positive_choice (c : Common r p) {u : X → ℝ} (m : Mass r u) :
    ∃ z ∈ ground r, 0 < p z ∧ 0 ≤ score r u z := by
  by_contra! h
  apply (c.safe _ m).not_gt
  apply sum_neg'
  · intro z hz
    rcases (c.pos z).eq_or_lt with d|l
    · rw [← d,zero_mul]
    exact (mul_neg_of_pos_of_neg l (h z hz l)).le
  have somepos : ∃ z ∈ ground r, 0 < p z := by
    by_contra! k
    have e := sum_nonpos k
    rw [c.norm] at e
    norm_num at e
  obtain ⟨z,hz,l⟩ := somepos
  exact ⟨z,hz,mul_neg_of_pos_of_neg l (h z hz l)⟩

theorem upper_formula (h : Mass r w) {z : V} (hz : z ∈ kept r x) :
    score (traceRow r (kept r x)) (upperAt r w x) z = 2*joint r w x z - freq r w x := by
  have d : score (traceRow r (kept r x)) (massAt r w x) z = score r w z :=
    push_score r w hz
  have e : score (traceRow r (kept r x)) (massAt r w x) z =
      score (lowerRow r x) (baseWeight r w x) z +
      score (traceRow r (kept r x)) (upperAt r w x) z := by
    have l : score (lowerRow r x) (baseWeight r w x) z =
        score (traceRow r (kept r x)) (lowerAt r w x) z := by
      let g (i : Views r x) := lowerAt r w x i * (sign z i.val:ℝ)
      change (∑ i : Lower r x, g i.val) = ∑ i : Views r x, g i
      rw [← sum_subtype (p := Original r x) (univ.filter (Original r x))
        (by simp) g]
      apply sum_filter_of_ne
      intro i _ n
      exact (original_or_zero h i).resolve_right (fun k => n (by simp [g,k]))
    rw [l,score,score,score,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← add_mul,show massAt r w x i = _ from two_weights w i.property]
    rfl
  rw [d,score_freq,lower_formula h] at e
  linarith only [e]

theorem Least.direction (b : Least r w) (hx : x ∈ ground r) :
    ∃ p, Common (traceRow r (kept r x)) p ∧
      ∃ z ∈ kept r x, 0 < p z ∧ freq r w x ≤ 2 * joint r w x z := by
  obtain ⟨q,c⟩ := b.law (b.still_live hx) (erase_ssubset hx)
  have m : Mass (traceRow r (kept r x)) (upperAt r w x) :=
    ⟨fun _ => atRow_nonneg b.mass _,fun _ _ => upper_mono b.rows⟩
  obtain ⟨z,hz,l,e⟩ := c.positive_choice m
  rw [trace_ground (erase_subset _ _)] at hz
  rw [upper_formula b.mass hz] at e
  exact ⟨q,c,z,hz,l,sub_nonneg.mp e⟩

theorem Boundary.payable (b : Boundary r w) (h : ChoiceAt r w x y)
    (d : 7 * joint r w x y ≤ size w) :
    ∃ i : Lower r x, y ∉ i.val.val ∧ 0 < upperAt r w x i.val := by
  have g := (b.fixed h).1
  have f := lower_formula b.mass x y
  have l : 0 ≤ score (lowerRow r x) (baseWeight r w x) y :=
    by linarith only [b.regular h.head,b.regular (mem_erase.mp h.other).2,f,d]
  have neg : (∑ i : Lower r x, upperAt r w x i.val * (sign y i.val.val:ℝ)) ≤ 0 := by
    simp only [score,testWeight,lowerRow,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at g
    unfold score baseWeight lowerRow at l
    linarith only [g,l]
  by_contra! hn
  apply neg.not_gt
  apply sum_pos'
  · intro i _
    by_cases e : y ∈ i.val.val
    · simpa [sign,e] using (show 0 ≤ upperAt r w x i.val from atRow_nonneg b.mass _)
    simpa [sign,e] using hn i e
  obtain ⟨j,hj⟩ := lower_iff.mpr (show (∃ a, r a = kept r x) ∧ x ∉ kept r x from
    ⟨b.coatom (b.minimal h.head),notMem_erase _ _⟩)
  change j.val.val = kept r x at hj
  refine ⟨j,mem_univ _,?_⟩
  have i : y ∈ j.val.val := hj.symm ▸ h.other
  have eq : insert x j.val.val = ground r := by rw [hj,kept,insert_erase h.head]
  simpa [sign,i,upperAt,eq] using b.top_positive
end
end Frankl
