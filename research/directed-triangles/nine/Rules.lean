import Pigeon

/-! Simple logical rules used by the term generator. -/
namespace Triangle.Strict.Nine.Board

theorem left (P Q : Prop) (h : P ∧ Q) (n : ¬P) : False := n h.1
theorem right (P Q : Prop) (h : P ∧ Q) (n : ¬Q) : False := n h.2

end Triangle.Strict.Nine.Board
