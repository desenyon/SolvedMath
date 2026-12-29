module
public import E.Mix

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {m : ℕ}
theorem add_inj {α : Type} {x : α} {u : Fin m → α} (h : Function.Injective u)
    (g : ∀ j, x ≠ u j) : Function.Injective (add x u) := by
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [add_zero,add_succ] at e
  · rfl
  · exact (g _ e).elim
  · exact (g _ e.symm).elim
  · rw [h e]
