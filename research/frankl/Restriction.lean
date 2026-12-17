import Delete

/-! Record the cut and one-coordinate conditions as part of an exact
reduction. The class still needs to be excluded. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {A B : Finset V} {x : V} {p : V → ℝ}

theorem tilt_formula (K : Finset V) (p : V → ℝ) (A : Finset V)
    (norm : ∑ y ∈ K, p y = 1) :
    tiltScore K p A = 2 * (∑ y ∈ K ∩ A, p y) - 1 := by
  have e : K ∩ A = K.filter (fun y => y ∈ A) := by ext; simp
  rw [tiltScore,e,sum_filter,← norm,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold sign
  split <;> simp; ring

theorem Failure.still_live (b : Failure r w) (hx : x ∈ ground r) :
    ((ground r).erase x).Nonempty := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  by_contra hn
  apply b.no_single hx
  refine ⟨i,?_⟩
  ext y
  rw [mem_singleton]
  constructor
  · intro hy
    by_contra ne
    exact hn ⟨y,mem_erase.mpr ⟨ne,row_sub r i hy⟩⟩
  exact fun e => e.symm ▸ hi

theorem Least.one_drop (b : Least r w) (hx : x ∈ ground r) :
    let K := (ground r).erase x
    (∃ q, Common (traceRow r K) q) ∧
    ∀ q, Common (traceRow r K) q → ∃ A B, A.Nonempty ∧ x ∉ B ∧ A ⊂ B ∧
      2 * (∑ y ∈ K ∩ A, q y) < 1 ∧ 1 < 2 * (∑ y ∈ K ∩ B, q y) ∧
      BrokenPair r w x A B := by
  have ne := b.still_live hx
  have s := erase_ssubset hx
  refine ⟨b.law ne s,fun q c => ?_⟩
  obtain ⟨A,B,g⟩ := b.reversal ne s.1 c
  have d := g.pair b.toFailure
  have n : A.Nonempty := by
    by_contra! h
    have z := d.twin
    rw [h] at z
    exact b.no_single hx (present z)
  have e := c.norm
  rw [trace_ground s.1] at e
  have lo := g.low
  have hi := g.high
  rw [tilt_formula _ _ _ e] at lo hi
  exact ⟨A,B,n,missing g.upper,g.sub,sub_neg.mp lo,sub_pos.mp hi,d⟩

structure Constrained (r : X → Finset V) (w : X → ℝ) : Prop where
  table : Table r
  mass : Mass r w
  no_single : ∀ x ∈ ground r, ¬∃ i, r i = {x}
  cuts : ∀ K, K.Nonempty → K ⊂ ground r →
    (∃ p, Common (traceRow r K) p) ∧
    ∀ p, Common (traceRow r K) p → ∃ A B, Reversal r w K p A B
  deletes : ∀ x ∈ ground r, let K := (ground r).erase x
    (∃ p, Common (traceRow r K) p) ∧
    ∀ p, Common (traceRow r K) p → ∃ A B, A.Nonempty ∧ x ∉ B ∧ A ⊂ B ∧
      2 * (∑ y ∈ K ∩ A, p y) < 1 ∧ 1 < 2 * (∑ y ∈ K ∩ B, p y) ∧
      BrokenPair r w x A B

def Restricted : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℝ),
    Constrained r w → ∃ y ∈ ground r, 0 ≤ score r w y

theorem Least.constrained (b : Least r w) : Constrained r w :=
  ⟨b.table,b.mass,fun _ => b.no_single,
    fun _ n s => ⟨b.law n s,fun _ => b.reversal n s.1⟩,fun _ => b.one_drop⟩

theorem restricted_iff : Conjecture ↔ Restricted := by
  constructor
  · exact fun hf V X d f r w c => real_iff.mp hf V X r w c.table c.mass
  intro h
  by_contra hn
  obtain ⟨V,X,d,f,r,w,b⟩ := choose_least hn
  obtain ⟨y,hy,e⟩ := h V X r w b.constrained
  exact (b.rare y hy).not_ge e
end
end Frankl
