module
public import N.Star

@[expose] public section
noncomputable section
namespace Lift

def base (t : Pattern) (d : D) : Set E := {x | match x with
  | none => d = none
  | some (b,i,s) => s = t i ∨ d = some (b,i)}

theorem cost_zero (m : Bool) : cost m 0 = 0 := by simp [cost,ones,pair]

theorem selected (m : Bool) (t : Pattern) (ht : parity t = 0) (d : D) :
    (mat m).Indep (base t d) := by
  apply kernel.mpr
  intro f outside rel
  obtain ⟨p,c⟩ := (relation m f).mp rel
  have u (b : Bool) (i : Fin 3) (a : d ≠ some (b,i)) : row f b (i,!t i) = 0 := by
    apply outside
    simp [base,a]
  have v (b : Bool) (a : ∀ i, d ≠ some (b,i)) : row f b = 0 :=
    (p b).zero t ht (fun i => u b i (a i))
  suffices h : ∀ b, row f b = 0 by
    rintro (_ | ⟨b,y⟩)
    · simpa [h,cost_zero] using c
    exact congrFun (h b) y
  rcases d with _ | ⟨b,j⟩
  · exact fun b => v b (by simp)
  have a := v (!b) (by simp)
  have e := outside none (by simp [base])
  have q : cost m (row f b) = 0 := by
    cases b <;> simp at a <;> simpa [e,a,cost_zero] using c
  have r := (p b).oneExtra t j (fun i hi => u b i (by simp [Ne.symm hi])) q
  intro z
  cases b <;> cases z <;> first | exact a | exact r

abbrev Seed := Bool × Bool

def star (s : Seed) : Pattern := ![s.1,s.2,xor s.1 s.2]

theorem even_star (s : Seed) : parity (star s) = 0 := by
  rw [parity,Fin.sum_univ_three]
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

def three : Fin 3 → Seed := ![(false,false),(true,false),(false,true)]

theorem covered : ∀ i : Fin 3, ∀ s : Bool, ∃ j, s = star (three j) i := by decide

theorem triple : ∃ A : Fin 3 → Set E, (∀ j m, (mat m).Indep (A j)) ∧ ∀ x, ∃ j, x ∈ A j := by
  refine ⟨fun j => base (star (three j)) none,fun j m => selected m _ (even_star _) _,?_⟩
  rintro (_ | ⟨b,i,s⟩)
  · exact ⟨0,rfl⟩
  obtain ⟨j,h⟩ := covered i s
  exact ⟨j,Or.inl h⟩
