import Density
import DeletionTest
/-! The reduction to DenseCase and the separate obstruction to the
common-distribution shortcut. -/

namespace Frankl
open Finset
theorem Least.row_count_bound {V X : Type} [DecidableEq V] [Fintype X]
    {r : X → Finset V} {w : X → ℝ} (b : Least r w) :
    ∃ y ∈ ground r, (2 * (Fintype.card X:ℝ) + 1) * size w ≤
      5 * (Fintype.card X:ℝ) * freq r w y := by
  obtain ⟨x,l⟩ := b.table.lowest w
  obtain ⟨y,hy,q⟩ := b.least_bound l
  have h := (mem_erase.mp hy).2
  have est : 2*size w + atRow r w (ground r) ≤ 5*freq r w y :=
    by linarith only [q,l.2 y h]
  exact ⟨y,h,by linarith only [b.rows.top_bound,
    mul_le_mul_of_nonneg_left est (Nat.cast_nonneg (Fintype.card X) (α := ℝ))]⟩
end Frankl
