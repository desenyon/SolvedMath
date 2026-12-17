import Seven

/-! Local tournaments and their first vertices in the absence of
directed triangles. Neighborhoods throughout refer to the rows T,
but a target of a column need not itself belong to T. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} {T U : Finset V} {r : V → V → Prop} {x y : V}

def CompleteOn (r : V → V → Prop) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → r x y ∨ r y x

structure LocalTournament (r : V → V → Prop) (T : Finset V) : Prop where
  before : ∀ x ∈ T, CompleteOn r (leftRows r T x)
  after : ∀ x ∈ T, CompleteOn r (rightRows r T x)

def First (r : V → V → Prop) (U : Finset V) (x : V) : Prop :=
  x ∈ U ∧ ∀ y ∈ U, y ≠ x → r x y

theorem CompleteOn.source (h : CompleteOn r U) (hr : IsOriented r)
    (ht : ¬HasTriangle r) (hu : U.Nonempty) : ∃ x, First r U x := by
  obtain ⟨x,hx,hm⟩ := exists_min_image U (fun v => (leftRows r U v).card) hu
  refine ⟨x,hx,?_⟩
  intro y hy hne
  refine (h x hx y hy hne.symm).resolve_right ?_
  intro e
  have hs : leftRows r U y ⊆ leftRows r U x := by
    intro z hz
    obtain ⟨hz,ez⟩ := mem_left.mp hz
    exact mem_left.mpr ⟨hz,(h z hz x hx (apart hr ez e)).resolve_right
      (fun f => ht ⟨z,y,x,ez,e,f⟩)⟩
  have he := eq_of_subset_of_card_le hs (hm y hy)
  have hy' : y ∈ leftRows r U x := mem_left.mpr ⟨hy,e⟩
  rw [← he] at hy'
  exact hr.loopless y (mem_left.mp hy').2

theorem LocalTournament.inherit (h : LocalTournament r T) (hs : U ⊆ T) :
    LocalTournament r U := by
  constructor
  · intro z hz x hx y hy
    obtain ⟨hx,ex⟩ := mem_left.mp hx
    obtain ⟨hy,ey⟩ := mem_left.mp hy
    exact h.before z (hs hz) x (mem_left.mpr ⟨hs hx,ex⟩) y (mem_left.mpr ⟨hs hy,ey⟩)
  intro z hz x hx y hy
  obtain ⟨hx,ex⟩ := mem_right.mp hx
  obtain ⟨hy,ey⟩ := mem_right.mp hy
  exact h.after z (hs hz) x (mem_right.mpr ⟨hs hx,ex⟩) y (mem_right.mpr ⟨hs hy,ey⟩)

variable [Fintype V]

open scoped Classical in
def absent (r : V → V → Prop) (T : Finset V) (x : V) : Finset V :=
  T.filter fun u => x ∈ neutral r u

@[simp] theorem mem_absent : y ∈ absent r T x ↔ y ∈ T ∧ x ∈ neutral r y := by
  classical
  simp only [absent,mem_filter]

theorem neutral_swap (h : x ∈ neutral r y) : y ∈ neutral r x := by
  obtain ⟨hn,e,f⟩ := mem_neutral.mp h
  exact mem_neutral.mpr ⟨hn.symm,f,e⟩

structure LocalCore (r : V → V → Prop) (d : ℕ) (T : Finset V) : Prop
    extends SquareCore r d T, LocalTournament r T

end
end Triangle
