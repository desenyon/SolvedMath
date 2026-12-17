import Crossing

/-! Every nonempty proper projection of a least failure admits common
laws. Its total fiber masses must decrease across each such law. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X]
    {r : X → Finset V} {w : X → ℝ} {K : Finset V}

def traces (r : X → Finset V) (K : Finset V) : Finset (Finset V) :=
  univ.image fun i => r i ∩ K

abbrev traceRow (r : X → Finset V) (K : Finset V) (a : ↥(traces r K)) : Finset V := a.val

def fiber (r : X → Finset V) (K : Finset V) (A : Finset V) : Finset X :=
  univ.filter fun i => r i ∩ K = A

def pushMass (r : X → Finset V) (w : X → ℝ) (K A : Finset V) : ℝ :=
  ∑ i ∈ fiber r K A, w i

theorem mem_traces {A : Finset V} : A ∈ traces r K ↔ ∃ i, r i ∩ K = A := by
  simp [traces]

theorem mem_fiber {A : Finset V} {i} : i ∈ fiber r K A ↔ r i ∩ K = A := by
  simp [fiber]

theorem row_sub (r : X → Finset V) (i : X) : r i ⊆ ground r :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

theorem trace_ground (sub : K ⊆ ground r) : ground (traceRow r K) = K := by
  ext y
  constructor
  · intro h
    obtain ⟨A,_,hy⟩ := mem_biUnion.mp h
    obtain ⟨i,eq⟩ := mem_traces.mp A.property
    exact (mem_inter.mp (show y ∈ r i ∩ K by rw [eq];exact hy)).2
  intro h
  obtain ⟨i,_,hy⟩ := mem_biUnion.mp (sub h)
  exact mem_biUnion.mpr ⟨⟨_,mem_traces.mpr ⟨i,rfl⟩⟩,mem_univ _,mem_inter.mpr ⟨hy,h⟩⟩

theorem Table.project (t : Table r) (ne : K.Nonempty) (sub : K ⊆ ground r) :
    Table (traceRow r K) := by
  apply original_table
  · intro A hA B hB
    obtain ⟨i,rfl⟩ := mem_traces.mp hA
    obtain ⟨j,rfl⟩ := mem_traces.mp hB
    obtain ⟨k,e⟩ := t.join i j
    exact mem_traces.mpr ⟨k,by rw [e,union_inter_distrib_right]⟩
  obtain ⟨y,hy⟩ := ne
  obtain ⟨i,_,e⟩ := mem_biUnion.mp (sub hy)
  exact ⟨_,mem_traces.mpr ⟨i,rfl⟩,y,mem_inter.mpr ⟨e,hy⟩⟩

theorem push_score (r : X → Finset V) (w : X → ℝ) {y : V} (hy : y ∈ K) :
    score (traceRow r K) (fun a => pushMass r w K a.val) y = score r w y := by
  unfold score traceRow
  rw [sum_coe_sort (traces r K) (fun A => pushMass r w K A * (sign y A:ℝ))]
  have e : ∀ i ∈ univ, r i ∩ K ∈ traces r K := fun i _ => mem_traces.mpr ⟨i,rfl⟩
  rw [← sum_fiberwise_of_maps_to e (fun i => w i * (sign y (r i):ℝ))]
  apply sum_congr rfl
  intro A _
  rw [pushMass,fiber,sum_mul]
  apply sum_congr rfl
  intro i hi
  simp [(mem_filter.mp hi).2.symm,sign,hy]

def tiltScore (K : Finset V) (p : V → ℝ) (A : Finset V) : ℝ :=
  ∑ y ∈ K, p y * (sign y A:ℝ)

structure Reversal (r : X → Finset V) (w : X → ℝ) (K : Finset V)
    (p : V → ℝ) (A B : Finset V) : Prop where
  lower : A ∈ traces r K
  upper : B ∈ traces r K
  sub : A ⊂ B
  low : tiltScore K p A < 0
  high : 0 < tiltScore K p B
  drop : pushMass r w K B < pushMass r w K A

theorem Least.law (b : Least r w) (ne : K.Nonempty) (s : K ⊂ ground r) :
    ∃ p, Common (traceRow r K) p :=
  b.smaller (b.table.project ne s.1) (by rw [trace_ground s.1];exact card_lt_card s)

theorem Failure.reversal (b : Failure r w) (ne : K.Nonempty) (s : K ⊆ ground r)
    {p} (c : Common (traceRow r K) p) : ∃ A B, Reversal r w K p A B := by
  let u (a : ↥(traces r K)) := pushMass r w K a.val
  have po (a) : 0 ≤ u a := sum_nonneg fun i _ => b.mass.pos i
  have bad y (hy : y ∈ ground (traceRow r K)) : score (traceRow r K) u y < 0 := by
    rw [trace_ground s] at hy
    exact (push_score r w hy).trans_lt (b.rare y (s hy))
  obtain ⟨i,j,e,lo,hi,d⟩ := c.cross u po bad (b.table.project ne s)
  unfold value at lo hi
  rw [trace_ground s] at lo hi
  exact ⟨_,_,i.property,j.property,e,lo,hi,d⟩

end
end Frankl
