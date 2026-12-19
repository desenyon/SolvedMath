import Frankl.Base

/-! A check of the covering inequality in Lemma 4.1 of arXiv:1711.02665v6.
The same family satisfies the conclusion of Frankl's conjecture. -/
namespace Frankl.CoveringCheck

def eight : Finset (Finset (Fin 4)) :=
  {{0,1}, {0,2}, {0,3}, {0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,2,3}}

theorem check :
    Closed eight ∧ Active eight ∧ Abundant eight ∧
    ¬ ∃ (x : Fin 4) (l : ℕ), eight.card ≤ 2^l - 1 ∧ 2^(l-1) ≤ (hit eight x).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∀ A ∈ eight, ∀ B ∈ eight, A ∪ B ∈ eight
    decide
  · exact ⟨{0,1}, by decide, 0, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · rintro ⟨x, l, h, t⟩
    have size : eight.card = 8 := by decide
    have bound : ∀ y : Fin 4, (hit eight y).card ≤ 7 := by decide
    have lo : 4 ≤ l := by
      by_contra! hl
      have hpow := Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) (show l ≤ 3 by omega)
      omega
    have hpow := Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) (show 3 ≤ l-1 by omega)
    have := bound x
    omega

end Frankl.CoveringCheck
