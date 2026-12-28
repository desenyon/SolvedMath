module
public import N.Game

@[expose] public section
namespace Paint
open Finset
variable {α ι : Type} [Fintype α] [Fintype ι]

theorem painting (M : ι → Matroid α) (q : ι → ℕ) (m : ι → α → ℕ) (w : α → ℕ)
    (d : ∀ i x, w x ≤ m i x)
    (input : ∀ i, ∃ p, Plan (M i) (q i) (m i) (fun _ => ∅) p) :
    Win M w (budget q m w) := by
  have inv : Maintain M q m (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun _ _ => ∅,fun _ _ => 0,input,fun _ _ => rfl,?_,?_⟩
    · exact fun _ _ _ _ _ _ => Nat.zero_le _
    exact fun _ => Nat.zero_le _
  exact strategy d inv w _ (fun _ => rfl) (fun _ => rfl)

end Paint
