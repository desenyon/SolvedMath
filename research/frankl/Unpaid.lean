import UnitCost

/-! Every common law of the projection sees a strictly negative
contribution from the second copies in a failure. -/
open Finset
namespace Frankl.Twins
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V} {q : V → ℝ}

theorem unpaid (b : Failure r w) (hx : x ∈ ground r) (c : Common (P r x) q) :
    mean (ground (P r x)) q (score (P r x) (cheap r w x)) < 0 := by
  have t : Table (P r x) := b.table.project (b.still_live hx) (erase_subset _ _)
  obtain ⟨y,hy,k⟩ := Joint.law_max c.toLaw (score r w) t
  rw [ground_eq] at hy
  have l := k.trans_lt (b.rare _ (mem_erase.mp hy).2)
  have eq : mean (ground (P r x)) q (score r w) =
      mean (ground (P r x)) q (score (P r x) (heavy r w x)) +
        mean (ground (P r x)) q (score (P r x) (cheap r w x)) := by
    unfold mean
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [ground_eq] at ha
    rw [split_score r w ha,mul_add]
  rw [eq] at l
  have z : 0 ≤ mean (ground (P r x)) q (score (P r x) (heavy r w x)) :=
    c.safe _ (heavy_mass b.rows x)
  linarith only [l,z]

theorem unpaid_at (b : Failure r w) (hx : x ∈ ground r) (c : Common (P r x) q) :
    ∃ y ∈ kept r x, 0 < q y ∧ score (P r x) (cheap r w x) y < 0 := by
  by_contra! no
  apply (unpaid b hx c).not_ge
  apply sum_nonneg
  intro y hy
  rw [ground_eq] at hy
  rcases (c.pos y).eq_or_lt with z|p
  · rw [← z,zero_mul]
  exact mul_nonneg p.le (no y hy p)

def Full (r : X → Finset V) (x : V) (k : Views r x) : Prop :=
  Twin r x k ∧ k.val = kept r x

theorem full_exists (t : Table r) (hx : x ∈ ground r) (h : ∃ i, r i = kept r x) :
    ∃ k : Views r x, Full r x k := by
  obtain ⟨i,hi⟩ := t.top
  have k : kept r x ∈ traces r (kept r x) :=
    mem_traces.mpr ⟨i,by rw [hi,inter_eq_right.mpr (erase_subset _ _)]⟩
  exact ⟨⟨_,k⟩,⟨h,i,by change r i = insert x (kept r x);rw [hi,kept,insert_erase hx]⟩,rfl⟩

theorem full_lowest (b : Least r w) (l : Lowest r w x) :
    ∃ k : Views r x, Full r x k :=
  full_exists b.table l.1 (b.coatom l)

theorem Full.ceiling {k : Views r x} (f : Full r x k) (b : Rows r w) (i : Views r x) :
    cheap r w x i ≤ cheap r w x k := by
  apply cheap_mono b _ f.1
  rw [f.2]
  exact view_sub i
end
end Frankl.Twins
