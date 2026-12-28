module
public import N.Bound

@[expose] public section
namespace Stars
open Finset

def fan (b : Bool) (i : I) : E := if b then right (i+3) else left i

def Legal (r p : I → Bool) :=
  ∀ i, ¬(p i = r i ∧ p (i+1) = r i) ∧
    ¬(p i = r i ∧ p (i+2) = r i ∧ r (i+1) = r i)

def inner0 : Finset E := ⟨(↑([20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] : List E) : Multiset E),by decide +kernel⟩
theorem zone_0 {f : E → Bool} (h : Valid G t f) : Patch t (sector false) :=
  fill inner0 (by decide +kernel) (by decide +kernel) (by decide +kernel) h

def inner1 : Finset E := ⟨(↑([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] : List E) : Multiset E),by decide +kernel⟩
theorem zone_1 {f : E → Bool} (h : Valid G s f) : Patch s (sector true) :=
  fill inner1 (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem wheels {f : E → Bool} (l : Valid G s f) (k : Valid G t f) (b : Bool) :
    Legal (fun i => f (rim i)) (fun i => f (fan b i)) := by
  have z : ∀ d : Bool, Patch (if d then s else t) (sector d) := by
    intro d; cases d
    · exact zone_0 k
    exact zone_1 l
  have h : Valid G (if b then s else t) f := by cases b; exact k; exact l
  have a : ∀ (d : Bool) (i : I), More (if d then s else t) (sector d)
      {vertex i,vertex (i+1)} {rim i,fan d i,fan d (i+1)} := by
    unfold More; decide +kernel
  have c : ∀ (d : Bool) (i : I), More (if d then s else t) (sector d)
      {vertex i,vertex (i+1),vertex (i+2)} {rim i,rim (i+1),fan d i,fan d (i+2)} := by
    unfold More; decide +kernel
  intro i
  constructor
  · rintro ⟨e,u⟩
    apply forbid h (z b) (a b i) (f (rim i))
    intro x m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> first | rfl | assumption
  rintro ⟨e,u,w⟩
  apply forbid h (z b) (c b i) (f (rim i))
  intro x m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl <;> first | rfl | assumption
