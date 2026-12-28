module
public import N.Repaint

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

variable [Finite E] [Finite V]

omit [Finite V] in
theorem confined (c : Core G P f t i y W) (j0 : j = t ∨ j = i)
    (e : In G a W) (p : a ∉ part P f j) (w : b ∈ part P f j)
    (k : Forest G (insert a (part P f j \ {b}))) :
    b ∈ occ G (Duo P f t i) W := by
  refine ⟨memDuo.mpr ⟨w.1,by rw [w.2]; exact j0⟩,?_⟩
  by_contra r
  have z : occ G (part P f j \ {b}) W = occ G (part P f j) W := by
    ext x
    simp only [occ,mem_ofPred_eq,mem_sdiff,mem_singleton_iff]
    grind
  have l : Tight G 1 (part P f j \ {b}) W := by
    unfold Tight; rw [z]; exact c.bothT _ j0
  exact forbid l e (fun u => p u.1) k

theorem route (c : Core G P f t i y W) (w : Walk G P f a n j) :
    (∀ g, Alter G P f g t i W → Walk G P g a n j) ∨
    ∃ b ∈ occ G (Duo P f t i) W, ∃ m < n, ∃ k, ∀ g, Alter G P f g t i W → Walk G P g b m k := by
  induction w with
  | @stop a j p k =>
    left
    intro g h
    specialize h j
    split at h
    · next r =>
      have q := changed (c.bothT j r) h.1 h.2 p k
      exact .stop q.1 q.2
    exact .stop (by rwa [h]) (by rwa [h])
  | @step a b j l n p u k w ih =>
    rcases ih with v|⟨e,h,m,z,r,t'⟩
    · by_cases x : b ∈ occ G (Duo P f t i) W
      · exact Or.inr ⟨b,x,n,by omega,l,v⟩
      left
      intro g h
      have t' := v g h
      specialize h j
      split at h
      · next r =>
        have o : ¬In G b W := fun q => x ⟨memDuo.mpr ⟨u.1,by rw [u.2]; exact r⟩,q⟩
        obtain ⟨aa,bb,ee⟩ := changed_step (c.bothT _ r) h.1 h.2 p u o k
        exact .step aa bb ee t'
      exact .step (by rwa [h]) (b := b) (by rwa [h]) (by rwa [h]) t'
    exact Or.inr ⟨e,h,m,by omega,r,t'⟩

theorem shorter (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P) (c : Core G P f t i y W)
    (e : a ∈ occ G (Duo P f t i) W) (w : Walk G P f a n j) :
    ∃ g, Good G P x t g ∧ ∃ m ≤ n, Walk G P g y (m+1) t := by
  have h : ∃ b ∈ occ G (Duo P f t i) W, ∃ m ≤ n, ∃ k, ∀ g, Alter G P f g t i W →
      Walk G P g b m k := by
    rcases route c w with p|⟨b,r,m,q,k,v⟩
    · exact ⟨a,e,n,le_rfl,j,p⟩
    exact ⟨b,r,m,q.le,k,v⟩
  obtain ⟨b,r,m,q,k,v⟩ := h
  obtain ⟨g,a',d',b',w'⟩ := repaint d z u c r
  exact ⟨g,d',m,q,.step (fun i => u i.1) b' w' (v g a')⟩
