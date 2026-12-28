module
public import N.Sets

@[expose] public section
noncomputable section
namespace Lift

def line (t : Pattern) : Row := fun p => if p.2 = t p.1 then 1 else 0

theorem line_rel (t : Pattern) (h : parity t = 1) :
    proj false (line t) ∧ cost false (line t) = 1 := by
  have a : ones (line t) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp [line,bit]
  have p : proj false (line t) := by
    intro i
    rw [a]
    cases v : t i <;> simp [pair,line,v,twice]
  exact ⟨p,p.last.trans a⟩

def both (j : Fin 3) : Row := fun p => if p.1 = j then 1 else 0

theorem both_rel (j : Fin 3) : proj true (both j) ∧ cost true (both j) = 1 := by
  constructor
  · intro i
    simp [pair,both,twice]
  simp [cost,ones,both]

variable {R : Set E}

theorem red (b m : Bool) (h : (mat m).Indep R) (e : none ∈ R)
    (g : Row) (p : proj m g) (q : cost m g = 1) (a : ∀ y, g y ≠ 0 → some (b,y) ∈ R) :
    False := by
  let f : E → F
    | none => 1
    | some (c,y) => if c = b then g y else 0
  have o : ∀ x, x ∉ R → f x = 0 := by
    rintro (_ | ⟨c,y⟩) u
    · exact (u e).elim
    by_cases v : c = b
    · subst c
      simpa [f] using (show g y = 0 from Classical.byContradiction fun w => u (a y w))
    simp [f,v]
  have u : row f b = g := by ext y; simp [row,f]
  have v : row f (!b) = 0 := by ext y; simp [row,f]
  have r : (∑ x, f x • col m x) = 0 := by
    apply (relation m f).mpr
    constructor
    · intro c
      have z : proj m (0 : Row) := by simp [proj,pair,ones]
      cases b <;> simp at v <;> cases c <;> first | rw [u]; exact p | rw [v]; exact z
    change 1 + _ = 0
    cases b <;> simp at v <;> simp [u,v,cost_zero,q,twice]
  exact one_ne_zero (kernel.mp h f o r none : (1 : F) = 0)

theorem missing (h : ∀ m, (mat m).Indep R) (e : none ∈ R) (b : Bool) (i : Fin 3) :
    ∃ s : Bool, some (b,i,s) ∉ R := by
  by_contra! u
  apply red b true (h true) e (both i) (both_rel i).1 (both_rel i).2
  rintro ⟨j,s⟩ a
  by_cases v : j = i
  · exact v.symm ▸ u s
  simp [both,v] at a

theorem not_red (h : ∀ m, (mat m).Indep R) (e : none ∈ R) (b : Bool)
    (t : Pattern) (u : parity t = 1) : ∃ i, some (b,i,t i) ∉ R := by
  by_contra! a
  apply red b false (h false) e (line t) (line_rel t u).1 (line_rel t u).2
  rintro ⟨i,s⟩ z
  by_cases v : s = t i
  · subst s
    exact a i
  simp [line,v] at z
