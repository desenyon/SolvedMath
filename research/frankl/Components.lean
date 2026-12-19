import Faces

/-! The finest splitting compatible with the internal edges is the
partition into undirected connected components. -/
open Finset Relation
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X Y : Type} [DecidableEq V] {r : X → Finset V} {s : Finset X}
    {D : Finset V} {i j : X} {w : X → ℝ} {d : ℕ}

def Step (r : X → Finset V) (s : Finset X) (D : Finset V) (i j : X) :=
  i ∈ s ∧ j ∈ s ∧ ∃ x ∈ D, r j = insert x (r i)

def component (r : X → Finset V) (s : Finset X) (D : Finset V) (i : X) :=
  s.filter fun j => EqvGen (Step r s D) i j

theorem component_eq (p : EqvGen (Step r s D) i j) :
    component r s D i = component r s D j := by
  ext k
  simp only [component,mem_filter]
  exact and_congr_right' ⟨fun q => .trans _ _ _ (.symm _ _ p) q,
    fun q => .trans _ _ _ p q⟩

theorem component_stable (r : X → Finset V) (s : Finset X) (D : Finset V) :
    Stable r s D (component r s D) :=
  fun x hx i hi j hj e => component_eq (.rel i j ⟨hi,hj,x,hx,e⟩)

theorem component_fiber (r : X → Finset V) (s : Finset X) (D : Finset V) (i : X) :
    (s.filter fun j => component r s D j = component r s D i) = component r s D i := by
  ext j
  rw [mem_filter]
  constructor
  · rintro ⟨hj,e⟩
    rw [← e]
    exact mem_filter.mpr ⟨hj,EqvGen.refl _⟩
  intro h
  obtain ⟨hj,p⟩ := mem_filter.mp h
  exact ⟨hj,(component_eq p).symm⟩

theorem constant_on_component {f : X → Y} (h : Stable r s D f)
    (p : EqvGen (Step r s D) i j) : f i = f j := by
  induction p with
  | rel i j e =>
    obtain ⟨hi,hj,x,hx,g⟩ := e
    exact h x hx i hi j hj g
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem large_component [Fintype X] (b : Least r w) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (ne : D.Nonempty) :
    ∃ i ∈ middle r w, 4^D.card < (component r (middle r w) D i).card^d := by
  obtain ⟨u,h,g⟩ := large_class b c sub ne (component_stable r (middle r w) D)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rw [component_fiber] at g
  exact ⟨i,hi,g⟩
end
end Frankl.Cube
