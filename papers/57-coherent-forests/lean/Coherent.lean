module
public import N.Route

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

variable [Finite E] [Finite V]

theorem chooseWall [Nontrivial K] (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P)
    (b : ¬Works G P x y K) (j : K) :
    ∃ i W, Core G P f t i y W ∧ (j = t ∨ j = i) := by
  by_cases e : t = j
  · obtain ⟨i,l⟩ := exists_ne t
    obtain ⟨W,c⟩ := wall d z u l.symm b
    exact ⟨i,W,c,Or.inl e.symm⟩
  obtain ⟨W,c⟩ := wall d z u e b
  exact ⟨j,W,c,Or.inr rfl⟩

theorem start [Nontrivial K] (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P)
    (b : ¬Works G P x y K) (w : Walk G P f y n j) :
    ∃ n, ∃ g, Good G P x t g ∧ Walk G P g y n t := by
  obtain ⟨i,W,c,e⟩ := chooseWall d z u b j
  cases w with
  | stop p h => exact (forbid (c.bothT j e) c.entry p h).elim
  | step p q r v =>
    obtain ⟨g,h,m,_,l⟩ := shorter d z u c (confined c e c.entry p q r) v
    exact ⟨_,g,h,l⟩

theorem improve [Nontrivial K] (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P)
    (b : ¬Works G P x y K) (w : Walk G P f y n t) :
    ∃ m < n, ∃ g, Good G P x t g ∧ Walk G P g y m t := by
  cases w with
  | stop p h =>
    obtain ⟨i,W,c,e⟩ := chooseWall d z u b t
    exact (forbid (c.bothT t e) c.entry p h).elim
  | @step _ a _ j r p q k v =>
    obtain ⟨i,W,c,e⟩ := chooseWall d z u b j
    have l := (confined c (Or.inl rfl) c.entry p q k).2
    cases v with
    | stop s h => exact (forbid (c.bothT j e) l s h).elim
    | step s a' r' v' =>
      obtain ⟨g,h,m,z',l'⟩ := shorter d z u c (confined c e l s a' r') v'
      exact ⟨_,by omega,g,h,l'⟩

theorem coherent [Fintype K] (z : x ∉ P) (u : y ∉ P)
    (d : Colors G (insert x P) f) (e : Colors G (insert y P) g) :
    Works G P x y K := by
  cases subsingleton_or_nontrivial K with
  | inl h =>
    have w : g = f := funext fun _ => Subsingleton.elim _ _
    exact ⟨f,d,w ▸ e⟩
  | inr h =>
    let t := f x
    have a : Good G P x t f := by
      constructor
      · intro i
        exact sparse_sub (d i) (fun _ m => ⟨Or.inr m.1,m.2⟩)
      apply sparse_sub (d t)
      rintro j (rfl|w)
      · exact ⟨Or.inl rfl,rfl⟩
      exact ⟨Or.inr w.1,w.2⟩
    by_contra b
    obtain ⟨n,i,v⟩ := path a.1 u e
    have p := start a z u b v
    obtain ⟨l,s,r⟩ := Nat.find_spec p
    obtain ⟨m,lt,t'⟩ := improve s z u b r
    exact lt.not_ge (Nat.find_min' p t')
