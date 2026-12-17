import Attach

/-! Exact scores and nondegeneracy of the family. -/
open Finset
namespace Frankl.Palette
variable {d n : ℕ}

def column (G : Ext d n) (y : U d n) : ℤ := ∑ S ∈ G, sign (some y) S

theorem column_sum (i : Index n) (y : Slot d) :
    column (F d n) (i,y) =
    (∑ a ∈ low d, sign y a)*((2:ℤ)^d+1)^(n+1) +
    (∑ a ∈ high d, sign y a)*((2:ℤ)^d)^(n+1) - 1 + sign (i,y) (red d n) := by
  have comb := sum_union_inter (s₁ := box n (low d)) (s₂ := box n (high d))
    (f := sign (i,y))
  rw [intersect,sum_singleton,box_sum,box_sum,low_card,high_card] at comb
  push_cast at comb
  have pos : sign (i,y) (univ : Finset (U d n)) = 1 := by simp [sign]
  rw [pos] at comb
  have eq (b : Bool) (S : Finset (U d n)) : sign (some (i,y)) (tag b S) =
      sign (i,y) S := by simp [sign]
  rw [column,F,sum_union (separate d n),sum_image (tag_injective _).injOn,
    sum_image (tag_injective _).injOn]
  simp only [eq]
  rw [extra,sum_erase_eq_sub (empty_p d n),B,
    sum_insert (by simpa using (red_ne d n).symm),sum_singleton,P]
  linarith only [comb]

theorem red_count (d : ℕ) (i : Index n) :
    column (F d n) (i,none) =
    (1-(2:ℤ)^d)*((2:ℤ)^d+1)^(n+1) + ((2:ℤ)^d)^(n+2) := by
  rw [column_sum,red_low,red_high,pow_succ _ (n+1)]
  simp only [sign,mem_red,ite_true]
  ring

theorem ordinary_count (i : Index n) (j : Fin d) :
    column (F d n) (i,some j) = ((2:ℤ)^d+1)^(n+1) - 2 := by
  rw [column_sum,ordinary_low,ordinary_high]
  have h : sign (i,some j) (red d n) = -1 := by simp [sign]
  rw [h]
  ring

theorem no_single (d n : ℕ) (y : Option (U d n)) : {y} ∉ F d n := by
  intro h
  rcases mem_union.mp h with k|k <;> obtain ⟨A,e,q⟩ := mem_image.mp k
  · simp only [B,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · simp [tag] at q
    have m (i : Index n) : some (i,none) = y := by
      apply mem_singleton.mp
      rw [← q]
      simp
    have g := (m 0).trans (m 1).symm
    have ne : (0:Index n) ≠ 1 := by simp [Index]
    exact ne (congrArg Prod.fst (Option.some.inj g))
  obtain ⟨a,ha⟩ := nonempty_of_ne_empty (mem_erase.mp e).1
  have y1 : none = y := mem_singleton.mp (q ▸ none_tag.mpr rfl)
  have y2 : some a = y := mem_singleton.mp (q ▸ some_tag.mpr ha)
  cases (y1.trans y2.symm)

theorem abundant (d n : ℕ) : Abundant (F d n) := by
  have a : (2:ℕ) ≤ 2^d+1 := by have := Nat.two_pow_pos d;omega
  have b : (4:ℕ) ≤ (2^d+1)^(n+2) := by
    calc
      4 = (2:ℕ)^2 := by decide
      _ ≤ (2^d+1)^2 := Nat.pow_le_pow_left a _
      _ ≤ (2^d+1)^(n+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have c := p_count d n
  exact ⟨none,by rw [pivot_count];omega,by rw [size,pivot_count];omega⟩
end Frankl.Palette
