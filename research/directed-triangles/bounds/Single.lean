import Gap

/-! A unique successor forces a unique predecessor in the maximized
graph. The neighboring sets of the two vertices are then determined. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

def Single (r : V → V → Prop) (x y : V) := ∀ v, r x v ↔ v = y

omit [Fintype V] in
theorem Single.edge (h : Single r x y) : r x y := (h y).mpr rfl

theorem Packed.reverse (k : Packed r) : Packed (rev r) := by
  refine ⟨k.toLeast.reverse,?_⟩
  intro s h sub i j e
  have hs : Least s := ⟨h,k.small⟩
  exact k.full (rev s) hs.reverse.toExample (fun x y v => sub y x v) j i e

theorem Single.targets (h : Single r x y) (k : Packed r) (z : V) :
    r y z ↔ z ∈ neutral r x := by
  constructor
  · intro yz
    exact (two_steps k.oriented k.free h.edge yz).resolve_left
      (fun e => k.oriented.loopless y ((h z).mp e ▸ yz))
  intro zn
  obtain ⟨u,xu,uz⟩ := k.via zn
  exact (h u).mp xu ▸ uz

theorem Single.flip (h : Single r x y) (k : Packed r) : Single (rev r) y x := by
  intro i
  change r i y ↔ _
  refine ⟨?_,fun e => e.symm ▸ h.edge⟩
  intro iy
  by_contra ne
  have ix : r i x := by
    by_contra nx
    have nn : i ∈ neutral r x := mem_neutral.mpr
      ⟨ne,fun xi => different k.oriented iy ((h i).mp xi),nx⟩
    exact k.oriented.asymmetric iy ((h.targets k i).mpr nn)
  obtain ⟨z,hz,zi⟩ := k.private_before ix
  exact k.free ⟨i,y,z,iy,(h.targets k z).mpr hz,zi⟩

theorem Single.not_single (h : Single r x y) (k : Packed r) (z : V) :
    ¬Single r y z := by
  classical
  intro m
  have e : neutral r x = {z} := by
    ext i
    rw [← h.targets k,m i,mem_singleton]
  have b := k.two_neutrals x
  rw [e,card_singleton] at b
  omega

end
end Triangle.Strict
