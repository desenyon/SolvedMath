module
public import N.Inside

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

def Alter (G : Ends E V) (P : Set E) (f g : E → K) (t i : K) (W : Set V) :=
  ∀ j, if j = t ∨ j = i then
    Forest G (occ G (part P g j) W) ∧
      ∀ e, ¬In G e W → (e ∈ part P g j ↔ e ∈ part P f j)
  else part P g j = part P f j

variable [Finite E] [Finite V]

theorem alter_good (d : Good G P x t f) (v : x ∉ P) (c : Core G P f t i y W)
    (h : Alter G P f g t i W) : Good G P x t g := by
  constructor
  · intro j
    specialize h j
    split at h
    · next r => exact glue (d.1 j) (c.bothT j r) h.1 (fun e b n => (h.2 e n).mp b)
    rw [h]
    exact d.1 j
  specialize h t
  rw [ite_eq_left (Or.inl rfl)] at h
  exact (changed (c.bothT t (Or.inl rfl)) h.1 h.2 (fun l => v l.1) d.2).2

theorem repaint (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P)
    (c : Core G P f t i y W) (a0 : a ∈ occ G (Duo P f t i) W) :
    ∃ g, Alter G P f g t i W ∧ Good G P x t g ∧
      a ∈ part P g t ∧ Forest G (insert y (part P g t \ {a})) := by
  let H := occ G (Duo P f t i) W
  obtain ⟨p,k,r⟩ := internal d u c a0
  let g := paint f t i H p (p a)
  have eq (e) (b : e ∈ H) := paint_inside (f := f) (p := p) (d := p a) b c.diff
  have out (e) (v : ¬In G e W) : g e = f e :=
    ite_eq_right (show e ∉ H from fun b => v b.2)
  have m (e) (b : e ∈ P) (v : In G e W) (l : g e = t ∨ g e = i) : e ∈ H := by
    by_contra h
    have o : g e = f e := ite_eq_right h
    exact h ⟨memDuo.mpr ⟨b,by rwa [o] at l⟩,v⟩
  have e : occ G (part P g t) W ⊆ part H p (p a) := by
    intro j h
    have a' := m j h.1.1 h.2 (Or.inl h.1.2)
    exact ⟨a',(eq j a').1.mp h.1.2⟩
  have h : Alter G P f g t i W := by
    intro j
    split
    · next l =>
      refine ⟨?_,fun e v => by simp only [part,mem_ofPred_eq,out e v]⟩
      rcases l with rfl|rfl
      · exact sparse_sub (k _) e
      apply sparse_sub (k (!p a))
      intro j h
      have a' := m j h.1.1 h.2 (Or.inr h.1.2)
      exact ⟨a',(eq j a').2.1.mp h.1.2⟩
    next l =>
      exact paint_other c.diff (fun e => l (Or.inl e)) (fun e => l (Or.inr e))
        (fun _ _ b => (memDuo.mp b.1).2)
  refine ⟨g,h,alter_good d z c h,⟨(memDuo.mp a0.1).1,(eq _ a0).1.mpr rfl⟩,?_⟩
  apply glue (d.1 t) (c.bothT t (Or.inl rfl))
  · apply sparse_sub r
    rintro b ⟨b'|b',w⟩
    · exact Or.inl b'
    exact Or.inr ⟨e ⟨b'.1,w⟩,b'.2⟩
  rintro j (rfl|b) n
  · exact (n c.entry).elim
  exact ⟨b.1.1,(out j n).symm.trans b.1.2⟩
