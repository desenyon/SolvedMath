import Restriction
/-! Approximate arbitrary masses on projected rows by increasing ones.
A local allowance is charged only on comparable reversals. -/
open Finset
namespace Frankl
noncomputable section
variable {Y V : Type} [DecidableEq V] [Fintype Y] {s : Y → Finset V}
    {m e g : Y → ℝ}

structure Allowance (s : Y → Finset V) (m e : Y → ℝ) : Prop where
  pos : ∀ i, 0 ≤ e i
  cover : ∀ ⦃i j⦄, s i ⊆ s j → m i ≤ m j + e i + e j

theorem Allowance.repair (a : Allowance s m e) (pos : ∀ i, 0 ≤ m i) :
    ∃ g, Mass s g ∧ ∀ i, m i - e i ≤ g i ∧ g i ≤ m i + e i := by
  let L j := univ.filter (fun i => s i ⊆ s j)
  have atj j : j ∈ L j := mem_filter.mpr ⟨mem_univ _,Subset.refl _⟩
  have ne j : (L j).Nonempty := ⟨j,atj j⟩
  let u i := max 0 (m i - e i)
  let g j := (L j).sup' (ne j) u
  have h j : u j ≤ g j := le_sup' u (atj j)
  refine ⟨g,⟨fun j => (le_max_left _ _).trans (h j),?_⟩,fun j => ⟨(le_max_right _ _).trans
    (h j),?_⟩⟩
  · intro i j ij
    exact sup'_le _ _ fun k hk => le_sup' u (show k ∈ L j from
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans ij⟩)
  apply sup'_le
  intro i hi
  refine max_le (add_nonneg (pos j) (a.pos j)) ?_
  linarith only [a.cover (show s i ⊆ s j from (mem_filter.mp hi).2)]

theorem allowance_iff (pos : ∀ i, 0 ≤ m i) :
    Allowance s m e ↔ ∃ g, Mass s g ∧ ∀ i, m i - e i ≤ g i ∧ g i ≤ m i + e i := by
  refine ⟨fun h => h.repair pos,?_⟩
  rintro ⟨g,h,q⟩
  exact ⟨fun i => by linarith [(q i).1,(q i).2], fun i j ij =>
    by linarith only [(q i).1,(q j).2,h.inc ij]⟩

theorem score_bound (s : Y → Finset V) (b : ∀ i, m i - e i ≤ g i ∧ g i ≤ m i + e i)
    (y : V) : score s g y ≤ score s m y + ∑ i, e i := by
  unfold score
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ⟨l,u⟩ := b i
  unfold sign
  split <;> simp only [Int.cast_neg,Int.cast_one] <;> linarith only [l,u]

theorem Allowance.transfer {p : V → ℝ} (a : Allowance s m e) (pos : ∀ i, 0 ≤ m i)
    (t : Table s) (c : Common s p) :
    0 ≤ (∑ y ∈ ground s, p y * score s m y) + ∑ i, e i ∧
    ∃ y ∈ ground s, 0 ≤ score s m y + ∑ i, e i := by
  obtain ⟨g,h,b⟩ := a.repair pos
  have z := c.safe g h
  have l := z.trans (sum_le_sum (s := ground s) (fun y _ =>
    mul_le_mul_of_nonneg_left (score_bound s b y) (c.pos y)))
  refine ⟨?_,c.toLaw.pick (fun y => score s m y + ∑ i, e i) l t⟩
  simpa only [mul_add,sum_add_distrib,← sum_mul,c.norm,one_mul] using l
end
end Frankl
