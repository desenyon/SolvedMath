import Ramsey.Base
/-! The three Clebsch graphs in the classical triangle-free coloring of K₁₆. -/
namespace DoubleStar

def palette (n : ℕ) : Fin 3 :=
  if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 15 then 0
  else if n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 11 then 1 else 2

def clebsch : Coloring (Fin 16) (Fin 3) where
  col x y := palette (x.val ^^^ y.val)
  symm x y := by rw [Nat.xor_comm]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem two : ∀ x y c, x = y ∨ clebsch.col x y ≠ c →
    ∃ u v, u ≠ v ∧ Common clebsch x y c u ∧ Common clebsch x y c v := by
  unfold Common
  decide +kernel

lemma frame16 : Frame clebsch 2 := by
  intro x y c h
  obtain ⟨u,v,ne,hu,hv⟩ := two x y c h
  refine ⟨fun i => if i.val = 0 then u else v,?_,?_⟩
  · intro i j hi
    dsimp only at hi; split at hi <;> split at hi <;> omega
  · intro i; dsimp only; split <;> assumption

theorem linear (a b : ℕ) :
    Bad 3 a b (16*((a+b+1)/14)) := by
  simpa using frame_bound clebsch frame16 ((a+b+1)/14) a b (by simp; omega)

theorem balanced (a : ℕ) : Bad 3 a a (16*(a/7)) := by
  simpa using frame_bound clebsch frame16 (a/7) a a (by simp; omega)

theorem improved (a : ℕ) (h : 448 ≤ a) :
    ∃ n, Bad 3 a a n ∧ 9*n ≥ 20*a := by
  exact ⟨_, balanced a, by omega⟩

theorem unbalanced (r : ℕ) :
    Bad 3 (14*r) (28*r) (48*r) := by
  have h := frame_bound clebsch frame16 (3*r) (14*r) (28*r) (by simp;omega)
  simpa only [Fintype.card_fin,← Nat.mul_assoc] using h
end DoubleStar
