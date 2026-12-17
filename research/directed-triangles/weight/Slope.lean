import Descent

/-! Select the largest of finitely many ratios using cross products only. -/
open Finset
namespace Triangle.ArcDual
variable {I : Type*}

theorem max_ratio (S : Finset I) (a b : I → ℤ) (hs : S.Nonempty)
    (hb : ∀ i ∈ S, 0 < b i) :
    ∃ i ∈ S, ∀ j ∈ S, b i * a j ≤ b j * a i := by
  classical
  have chain {i j k : I} (h : 0 < b i) (g : 0 < b j) (l : 0 < b k)
      (hij : b i * a j ≤ b j * a i) (hjk : b j * a k ≤ b k * a j) :
      b i * a k ≤ b k * a i := by
    apply le_of_mul_le_mul_left _ g
    calc
      _ = b i * (b j * a k) := by ring
      _ ≤ b i * (b k * a j) := mul_le_mul_of_nonneg_left hjk h.le
      _ = b k * (b i * a j) := by ring
      _ ≤ b k * (b j * a i) := mul_le_mul_of_nonneg_left hij l.le
      _ = _ := by ring
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert x S hx ih =>
    by_cases e : S.Nonempty
    · obtain ⟨y,hy,hm⟩ := ih e (fun _ h => hb _ (mem_insert_of_mem h))
      have hy' : y ∈ insert x S := mem_insert_of_mem hy
      have hx' := mem_insert_self x S
      rcases le_total (b x * a y) (b y * a x) with h|h
      · refine ⟨x,hx',?_⟩
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact le_rfl
        exact chain (hb x hx') (hb y hy') (hb z (mem_insert_of_mem hz)) h (hm z hz)
      refine ⟨y,hy',?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact h
      exact hm z hz
    rw [not_nonempty_iff_eq_empty.mp e]
    simp

end Triangle.ArcDual
