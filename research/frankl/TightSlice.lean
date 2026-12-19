import JointFace

/-! At three sevenths, split the repaired projection into the heavier
copies and the upper copies containing the chosen element. Both parts
are increasing, so the common law must balance them separately. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V} {q : V → ℝ}

def upperSlice (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) :=
  if y ∈ i.val then upperAt r w x i else 0

theorem Rows.slice_mass (b : Rows r w) (x y : V) : Mass (P r x) (upperSlice r w x y) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold upperSlice
    split
    · exact atRow_nonneg b.mass _
    exact le_rfl
  intro i j h
  change i.val ⊆ j.val at h
  by_cases t : y ∈ i.val
  · simp only [upperSlice,t,h t,ite_true]
    exact upper_mono b h
  simp only [upperSlice,t,ite_false]
  split
  · exact atRow_nonneg b.mass _
  exact le_rfl

theorem Boundary.slice_repair (b : Boundary r w) (x y : V) (i : Views r x) :
    massAt r w x i - price r w x y i ≤ (heavy r w x + upperSlice r w x y) i ∧
    (heavy r w x + upperSlice r w x y) i ≤ massAt r w x i + price r w x y i := by
  have el : 0 ≤ lowerAt r w x i := atRow_nonneg b.mass _
  have eu : 0 ≤ upperAt r w x i := atRow_nonneg b.mass _
  rw [show massAt r w x i = lowerAt r w x i + upperAt r w x i from
    two_weights w i.property,Pi.add_apply,heavy]
  by_cases o : Original r x i
  · rcases eu.eq_or_lt with z|p
    · by_cases t : y ∈ i.val <;> simp [price,upperSlice,o,t,← z,max_eq_left el]
    have e : lowerAt r w x i = upperAt r w x i := by
      obtain ⟨j,hj⟩ := o
      obtain ⟨l,hl⟩ := present p
      rw [lowerAt,upperAt,← hl,← hj,b.table.at_present,b.table.at_present]
      exact b.flat j l x (by rw [hj,hl])
    by_cases t : y ∈ i.val <;> simp [price,upperSlice,o,t,e,eu]
  have z := (original_or_zero b.mass i).resolve_left o
  by_cases t : y ∈ i.val <;> simp [price,upperSlice,o,t,z,max_eq_right eu]
  linarith only [eu]

theorem Boundary.tight_slice (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) :
    mean (ground (P r x)) q (score (P r x) (heavy r w x)) = 0 ∧
    mean (ground (P r x)) q (score (P r x) (upperSlice r w x y)) = 0 := by
  have a := c.safe _ (heavy_mass b.rows x)
  have d := c.safe _ (b.rows.slice_mass x y)
  have e : mean (ground (P r x)) q
      (score (P r x) (heavy r w x + upperSlice r w x y)) ≤ 0 := by
    unfold mean
    rw [ground_eq]
    apply sum_nonpos
    intro z hz
    apply mul_nonpos_of_nonneg_of_nonpos (c.pos z)
    have l := score_bound (traceRow r (kept r x)) (b.slice_repair x y) z
    rw [show score _ (massAt r w x) z = _ from push_score r w hz,score_freq r w] at l
    linarith only [l,price_sum b.mass h.other,b.cap x h.head,b.cap y (mem_erase.mp h.other).2,
      b.cap z (mem_erase.mp hz).2,h.test]
  have s : mean (ground (P r x)) q
      (score (P r x) (heavy r w x + upperSlice r w x y)) =
      mean (ground (P r x)) q (score (P r x) (heavy r w x)) +
      mean (ground (P r x)) q (score (P r x) (upperSlice r w x y)) := by
    simp only [mean,score_add,mul_add,sum_add_distrib]
  unfold mean at e s ⊢
  constructor <;> linarith only [a,d,e,s]

/-- The balance of a tight test holds separately at every positive
weight. Within one such level a lower set has nonpositive total tilt. -/
theorem Common.level_lower (c : Common r q) (m : Mass r w)
    (e : mean (ground r) q (score r w) = 0) {d : ℝ} (p : 0 < d)
    (s : Finset X) (l : ∀ i j, r i ⊆ r j → j ∈ s → i ∈ s) :
    ∑ i ∈ s.filter (fun j => w j = d), value r q i ≤ 0 := by
  let t := insert 0 ((univ.filter fun j => w j < d).image w)
  obtain ⟨a,ha,h⟩ := exists_max_image t id (show t.Nonempty from ⟨0,mem_insert_self ..⟩)
  have na : 0 ≤ a := h 0 (mem_insert_self ..)
  have ad : a < d := by
    rcases mem_insert.mp ha with b|b
    · exact b.symm ▸ p
    obtain ⟨j,hj,rfl⟩ := mem_image.mp b
    exact (mem_filter.mp hj).2
  let u := s.filter fun j => w j = d
  let g i := if i ∈ u then a else w i
  have mg : Mass r g := by
    refine ⟨fun i => by unfold g;split;exact na;exact m.pos i,?_⟩
    intro i j ij
    have a' (k : X) : g k ≤ w k := by
      by_cases z : k ∈ u
      · simpa [g,z,(mem_filter.mp z).2] using ad.le
      simp [g,z]
    by_cases z : j ∈ u
    · rw [show g j = a from ite_eq_left z]
      have sm := m.inc ij
      rw [(mem_filter.mp z).2] at sm
      rcases sm.eq_or_lt with f|f
      · have zi : i ∈ u := mem_filter.mpr ⟨l i j ij (mem_filter.mp z).1,f⟩
        simp [g,zi]
      exact (a' i).trans (h (w i) (mem_insert_of_mem (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ i,f⟩,rfl⟩)))
    rw [show g j = w j from ite_eq_right z]
    exact (a' i).trans (m.inc ij)
  have z : 0 ≤ mean (ground r) q (score r g) := c.safe _ mg
  rw [Twins.expand] at z e
  have eq : (d - a) * ∑ i ∈ u, value r q i =
      (∑ i, w i * value r q i) - ∑ i, g i * value r q i := by
    rw [mul_sum,← sum_sub_distrib]
    rw [show u = univ.filter (fun i => i ∈ u) by simp,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ u
    · simp only [hi,ite_true,g,(mem_filter.mp hi).2,sub_mul]
    simp [g,hi]
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr ad)
  rw [eq,e]
  exact sub_nonpos.mpr z

theorem Boundary.slice_full_load (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) {i : Views r x} (o : ¬Original r x i)
    (p : 0 < upperSlice r w x y i) : load q i = 1 := by
  have yi : y ∈ i.val := by
    by_contra n
    simp [upperSlice,n] at p
  rw [upperSlice,ite_eq_left yi] at p
  have e := c.norm
  rw [ground_eq] at e
  rw [load,← e]
  apply sum_subset (view_sub i)
  intro z hz nz
  exact le_antisymm (not_lt.mp fun d => nz (b.belongs h c hz d o yi p)) (c.pos _)

/-- A trace of above-average load in the upper slice contains a
strictly smaller repeated trace at the same weight, of below-average
load. In particular this applies to every upper-only copy in the slice. -/
theorem Boundary.slice_descent (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) {i : Views r x} (yi : y ∈ i.val)
    (p : 0 < upperAt r w x i) (a : 1 < 2 * load q i) :
    ∃ j : Views r x, j.val ⊂ i.val ∧ y ∈ j.val ∧
      upperAt r w x j = upperAt r w x i ∧ Light r w x q j := by
  let s := univ.filter (fun j : Views r x => j.val ⊆ i.val)
  have l (j k : Views r x) (jk : P r x j ⊆ P r x k) (ks : k ∈ s) : j ∈ s :=
    mem_filter.mpr ⟨mem_univ _,Subset.trans jk (mem_filter.mp ks).2⟩
  let u := s.filter fun j => upperSlice r w x y j = upperAt r w x i
  have e : ∑ j ∈ u, value (P r x) q j ≤ 0 :=
    c.level_lower (b.rows.slice_mass x y) (b.tight_slice h c).2 p s l
  have n : ∃ j ∈ u, value (P r x) q j < 0 := by
    by_contra! g
    apply e.not_gt
    apply sum_pos' g
    exact ⟨i,by simp [u,s,upperSlice,yi],by rw [load_value c];exact sub_pos.mpr a⟩
  obtain ⟨j,hj,z⟩ := n
  obtain ⟨sj,ej⟩ := mem_filter.mp hj
  rw [load_value c] at z
  have d := sub_neg.mp z
  have o : Original r x j := by
    by_contra bad
    rw [b.slice_full_load h c bad (ej.symm ▸ p)] at d
    norm_num at d
  have yj : y ∈ j.val := by
    by_contra bad
    simp [upperSlice,bad] at ej
    exact p.ne ej
  rw [upperSlice,ite_eq_left yj] at ej
  have v : 0 < upperAt r w x j := ej.symm ▸ p
  have u' := present v
  have k : 0 < cheap r w x j := by
    rw [b.rows.cheap_of_upper j u']
    obtain ⟨m,hm⟩ := o
    rw [lowerAt,← hm,b.table.at_present]
    exact b.all_pos m
  refine ⟨j,⟨(mem_filter.mp sj).2,?_⟩,yj,ej,⟨⟨o,u'⟩,k,d⟩⟩
  intro ij
  have eq : i = j := Subtype.ext (Subset.antisymm ij (mem_filter.mp sj).2)
  rw [eq] at a
  exact d.not_ge a.le

end
end Frankl
