import Lower

/-! For a chosen retained coordinate y, pay at the lower endpoint if
it misses y, and at the upper endpoint otherwise. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ} {x : V}

def price (r : X → Finset V) (w : X → ℝ) (x y : V) (i : Views r x) : ℝ :=
  if (Original r x i ↔ y ∉ i.val) then upperAt r w x i else 0

def testRow (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) : ℝ :=
  if Original r x i then lowerAt r w x i + 2*upperAt r w x i else 0

theorem test_score (r : X → Finset V) (w : X → ℝ) (x y : V) :
    score (lowerRow r x) (testWeight r w x) y =
      score (traceRow r (kept r x)) (testRow r w x) y := by
  let g (i : Views r x) := (lowerAt r w x i + 2*upperAt r w x i) * (sign y i.val:ℝ)
  have eq : (∑ i : Lower r x, g i.val) =
      ∑ i : Views r x, if Original r x i then g i else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) g).symm
  unfold score testRow
  simp only [ite_mul,zero_mul]
  exact eq

theorem Rows.price_ok (b : Rows r w) (x y : V) :
    Allowance (traceRow r (kept r x)) (massAt r w x) (price r w x y) := by
  have pos (i) : 0 ≤ price r w x y i := by
    unfold price
    split
    · exact atRow_nonneg b.mass _
    exact le_rfl
  refine b.budget _ pos ?_
  intro i j s d
  obtain ⟨_,g,h,n⟩ := b.charge i j s d
  have a : Original r x i := present (b.pair_of_drop i.property j.property s d).base
  have z : ¬Original r x j := n
  by_cases e : y ∈ i.val
  · have f := s e
    have l : price r w x y j = upperAt r w x j := by simp [price,z,f]
    linarith only [g,h,l,pos i]
  have l : price r w x y i = upperAt r w x i := by simp [price,a,e]
  linarith only [g,l,pos j]

theorem price_identity (h : Mass r w) (y : V) (i : Views r x) :
    2*price r w x y i + testRow r w x i*(sign y i.val:ℝ) =
      massAt r w x i * (sign y i.val:ℝ) + upperAt r w x i := by
  have e : massAt r w x i = lowerAt r w x i + upperAt r w x i :=
    two_weights w i.property
  rw [e]
  by_cases q : Original r x i
  · by_cases t : y ∈ i.val <;> simp [price,testRow,q,t,sign]; ring
  have z := (original_or_zero h i).resolve_left q
  by_cases t : y ∈ i.val <;> simp [price,testRow,q,t,z,sign]; ring

theorem price_sum (h : Mass r w) {y : V} (hy : y ∈ kept r x) :
    2 * (∑ i, price r w x y i) + score (lowerRow r x) (testWeight r w x) y =
      2*freq r w y - size w + freq r w x := by
  rw [test_score,← score_freq,← push_score r w hy,← sum_upperAt,score,score,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => price_identity h y i)

theorem Least.switch_bound (b : Least r w) (hx : x ∈ ground r) :
    ∃ y ∈ kept r x, ∃ z ∈ kept r x, 3*size w ≤ freq r w x + 2*freq r w y + 4*freq r w z := by
  obtain ⟨y,hy,good⟩ := b.lower_wins hx
  obtain ⟨z,hz,k⟩ := b.arbitrary hx (b.rows.price_ok x y)
  exact ⟨y,hy,z,hz,by linarith only [good,k,price_sum b.mass hy]⟩

theorem Least.three_sevenths (b : Least r w) :
    ∃ y ∈ ground r, 3 * size w ≤ 7 * freq r w y := by
  obtain ⟨x,hx⟩ := b.table.has_ground
  obtain ⟨y,hy,z,hz,g⟩ := b.switch_bound hx
  obtain ⟨a,ha,top⟩ := exists_max_image _ (freq r w) b.table.has_ground
  exact ⟨a,ha,by linarith only [g,top x hx,top y (mem_erase.mp hy).2,top z (mem_erase.mp hz).2]⟩
end
end Frankl
