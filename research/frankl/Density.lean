import LocalCost
/-! A new reduction to the remaining weighted class. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {K : Finset V}

def CostRule (r : X → Finset V) (w : X → ℝ) : Prop :=
  ∀ K : Finset V, K ⊆ ground r → ∀ p, Common (traceRow r K) p →
  ∀ e, CutCost (traceRow r K) (fun a => pushMass r w K a.val) p e →
  (∑ y ∈ K, p y * (size w - 2 * freq r w y)) ≤
    ∑ i, e i * |tiltScore K p i.val|

theorem Rows.cost_rule (h : Rows r w) : CostRule r w := by
  intro K s p c e a
  have m := a.estimate (fun i => sum_nonneg (fun j _ => h.mass.pos j)) c
  have d : (∑ y ∈ K, p y * (size w - 2 * freq r w y)) =
      -(∑ y ∈ K, p y * score (traceRow r K) (fun i => pushMass r w K i.val) y) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y hy
    rw [push_score _ _ hy,score_freq]
    ring
  unfold value at m
  rw [trace_ground s] at m
  rw [d]
  rw [add_comm] at m
  exact neg_le_iff_add_nonneg.mpr m

theorem Rows.top_bound (h : Rows r w) :
    size w ≤ (Fintype.card X:ℝ) * atRow r w (ground r) := by
  have e i := h.increasing (row_sub r i) h.table.top
  simp only [h.table.at_present] at e
  simpa only [size,sum_const,nsmul_eq_mul,card_univ] using
    (sum_le_sum (s := univ) fun i _ => e i)

structure Narrow (r : X → Finset V) (w : X → ℝ) : Prop extends Constrained r w where
  top : 0 < atRow r w (ground r)
  costs : CostRule r w
  per_element : ∀ x ∈ ground r, ∀ e, Allowance (traceRow r (kept r x)) (massAt r w x) e →
    ∃ y ∈ kept r x, size w ≤ 2 * freq r w y + ∑ i, e i
  minimum : ∀ x, Lowest r w x →
    (∃ i, r i = kept r x) ∧
    ∃ y ∈ kept r x, 2*size w + atRow r w (ground r) ≤ 4*freq r w y + freq r w x
  density : ∃ y ∈ ground r, 2 * size w < 5 * freq r w y

theorem Least.narrow (b : Least r w) : Narrow r w :=
  ⟨b.constrained,b.top_positive,b.rows.cost_rule,fun _ h _ => b.arbitrary h,
    fun _ l => ⟨b.coatom l,b.least_bound l⟩,b.two_fifths⟩

def DenseCase : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℝ),
    Narrow r w → ∃ y ∈ ground r, size w ≤ 2 * freq r w y

theorem dense_iff : Conjecture ↔ DenseCase := by
  constructor
  · intro h V X _ _ r w k
    obtain ⟨y,hy,g⟩ := real_iff.mp h V X r w k.table k.mass
    rw [score_freq] at g
    exact ⟨y,hy,sub_nonneg.mp g⟩
  intro h
  by_contra hn
  obtain ⟨V,X,d,f,r,w,b⟩ := choose_least hn
  obtain ⟨y,hy,z⟩ := h V X r w b.narrow
  have bad := b.rare y hy
  rw [score_freq] at bad
  exact bad.not_ge (sub_nonneg.mpr z)
end
end Frankl
