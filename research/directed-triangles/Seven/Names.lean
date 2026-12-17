import Seven.Core

open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {n : ℕ} {a b c d e f g : V}

def Names (T : Finset V) (a b c d e f g : V) : Prop :=
  ∀ v, v ∈ T ↔ v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f ∨ v = g

omit [Fintype V] in
theorem Names.all (h : Names T a b c d e f g) :
    a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T ∧ e ∈ T ∧ f ∈ T ∧ g ∈ T := by
  simp [h _]

theorem Names.no_positive (h : Names T a b c d e f g) (k : SquareCore r n T)
    (w : V → ℤ) (ha : 0 < score r a w) (hb : 0 < score r b w) (hc : 0 < score r c w)
    (hd : 0 < score r d w) (he : 0 < score r e w) (hf : 0 < score r f w)
    (hg : 0 < score r g w) : False := by
  have hs (v : V) (hv : v ∈ T) : 0 ≤ score r v w := by
    rcases (h v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  exact ha.ne' (k.balanced.equal w hs a h.all.1)

theorem SquareCore.opposite (k : SquareCore r n T) {x y u v : V}
    (e₁ : r x u) (e₂ : r u y) (e₃ : r y v) (e₄ : r v x) :
    entry r x y = -1 :=
  entry_minus.mpr (Cycle.diagonal (show Cycle r x u y v from ⟨e₁,e₂,e₃,e₄⟩) k.hr k.ht)

end
end Triangle
