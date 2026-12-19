import GraphEleven

/-! The comparison bit for a prefix is witnessed by a winning
comparison on the remaining suffix. This is needed in only one
direction. Equal bits advance the comparison by one place. -/
namespace Triangle.Strict.Order11
noncomputable section

def moved (i j : ℕ) (p : ℕ × ℕ) :=
  !(swap i j p.1 == p.1 && swap i j p.2 == p.2)

theorem filter_wins {r : ℕ → ℕ → Prop} {i j : ℕ} {l : List (ℕ × ℕ)}
    (w : Wins r i j l) : Wins r i j (l.filter (moved i j)) := by
  induction l with
  | nil => exact w
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    rw [Wins] at w
    rw [List.filter_cons]
    split
    · rw [Wins]
      exact ⟨w.1,fun h => ih (w.2 h)⟩
    next e =>
      have k : swap i j x = x ∧ swap i j y = y := by simpa [moved] using e
      apply ih
      exact w.2 (by rw [k.1,k.2])

namespace Opt
variable (b : Opt) (i j : ℕ)

def pending (n : ℕ) := Wins b.arc i j ((word.filter (moved i j)).drop n)

theorem start (hi : decide (i < 11) = true) (hj : decide (j < 11) = true) :
    b.pending i j 0 := filter_wins (b.lex i j (of_decide_eq_true hi) (of_decide_eq_true hj))

end Opt

def Gate (p q tail : Prop) : Prop := (q → p) ∧ ((p ↔ q) → tail)

theorem less (p q tail : Prop) (g : Gate p q tail) (e : q) (h : ¬p) : False := h (g.1 e)
theorem zero (p q tail : Prop) (g : Gate p q tail) (e : ¬p) (h : ¬q) (t : ¬tail) :
    False := t (g.2 (iff_of_false e h))
theorem one (p q tail : Prop) (g : Gate p q tail) (e : p) (h : q) (t : ¬tail) :
    False := t (g.2 (iff_of_true e h))

end
end Triangle.Strict.Order11
