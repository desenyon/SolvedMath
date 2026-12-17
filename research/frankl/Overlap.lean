import Triggers

/-! The common law on avoiding rows has to be supported on tied
coordinates. Among them there is one with a small intersection. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ}
    {x y : V}

theorem Boundary.tie (b : Boundary r w) (hx : x ∈ ground r)
    {p : V → ℝ} (c : Common (lowerRow r x) p)
    (hy : y ∈ ground (lowerRow r x)) (pos : 0 < p y) : ChoiceAt r w x y := by
  refine ⟨hx,lower_ground r x hy,?_⟩
  by_contra! bad
  apply (c.safe _ (b.rows.test_mass x)).not_gt
  apply sum_neg'
  · intro j hj
    have z := b.no_gain hx (lower_ground r x hj)
    exact mul_nonpos_of_nonneg_of_nonpos (c.pos j)
      (by linarith only [z,b.rows.savings_pos x j])
  exact ⟨y,hy,mul_neg_of_pos_of_neg pos bad⟩

theorem Boundary.select (b : Boundary r w) (hx : x ∈ ground r)
    {u} (m : Mass (lowerRow r x) u) :
    ∃ y, ChoiceAt r w x y ∧ 0 ≤ score (lowerRow r x) u y := by
  have t := b.lower_table hx
  obtain ⟨p,c⟩ := b.smaller t ((card_le_card (lower_ground r x)).trans_lt
    (card_lt_card (erase_ssubset hx)))
  have somepos : ∃ y ∈ ground (lowerRow r x), 0 < p y := by
    by_contra! h
    have e := sum_nonpos h
    rw [c.norm] at e
    norm_num at e
  by_contra! no
  apply (c.safe u m).not_gt
  apply sum_neg'
  · intro y hy
    rcases (c.pos y).eq_or_lt with z|l
    · rw [← z,zero_mul]
    exact (mul_neg_of_pos_of_neg l (no y (b.tie hx c hy l))).le
  obtain ⟨y,hy,h⟩ := somepos
  exact ⟨y,hy,mul_neg_of_pos_of_neg h (no y (b.tie hx c hy h))⟩

def joint (r : X → Finset V) (w : X → ℝ) (x y : V) : ℝ :=
  ∑ i, if x ∈ r i ∧ y ∈ r i then w i else 0

def baseWeight (r : X → Finset V) (w : X → ℝ) (x : V) (i : Lower r x) :=
  lowerAt r w x i.val

theorem Rows.base_mass (b : Rows r w) (x : V) : Mass (lowerRow r x) (baseWeight r w x) :=
  ⟨fun _ => atRow_nonneg b.mass _,fun _ j e => b.increasing e j.property⟩

theorem base_sum (h : Mass r w) (x y : V) :
    score (lowerRow r x) (baseWeight r w x) y =
      ∑ i, if x ∈ r i then 0 else w i * (sign y (r i):ℝ) := by
  let g (i : Views r x) := lowerAt r w x i * (sign y i.val:ℝ)
  have eq : (∑ i : Lower r x, g i.val) = ∑ i : Views r x, g i := by
    rw [← sum_subtype (p := Original r x) (univ.filter (Original r x))
      (by simp) g]
    apply sum_filter_of_ne
    intro i _ n
    exact (original_or_zero h i).resolve_right (fun d => n (by simp [g,d]))
  let f (i : X) : Views r x := ⟨_,mem_traces.mpr ⟨i,view r x i⟩⟩
  change (∑ i : Lower r x, g i.val) = _
  rw [eq,← sum_fiberwise univ f (fun i => if x ∈ r i then 0 else w i * (sign y (r i):ℝ))]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]
  unfold g lowerAt atRow
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  have e : f i = j ↔ (r i).erase x = j.val := Subtype.ext_iff
  by_cases d : x ∈ r i
  · have ne : r i ≠ j.val := by
      intro eqv
      exact missing j.property (show x ∈ j.val by rw [← eqv];exact d)
    simp [ne,d]
  have f' : f i = j ↔ r i = j.val := by rw [e,erase_eq_of_notMem d]
  by_cases t : r i = j.val
  · simp [f',t,missing j.property]
  simp [f',t]

theorem lower_formula (h : Mass r w) (x y : V) :
    score (lowerRow r x) (baseWeight r w x) y =
      2 * freq r w y - 2 * joint r w x y - size w + freq r w x := by
  rw [base_sum h,freq,freq,joint,size,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases d : x ∈ r i <;> by_cases t : y ∈ r i <;> simp [d,t,sign] ; ring

theorem Boundary.sparse (b : Boundary r w) (hx : x ∈ ground r) :
    ∃ y, ChoiceAt r w x y ∧ 7 * joint r w x y ≤ size w := by
  obtain ⟨y,c,score⟩ := b.select hx (b.rows.base_mass x)
  rw [lower_formula b.mass] at score
  exact ⟨y,c,by linarith only [score,b.cap x hx,b.cap y (mem_erase.mp c.other).2]⟩
end
end Frankl
