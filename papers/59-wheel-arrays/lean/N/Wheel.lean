module
public import N.Digits

@[expose] public section
namespace Shift
open Set Function

abbrev Node (m : ℕ) := Option (Bool × ZMod m)
abbrev Edge (m : ℕ) := Bool × Bool × ZMod m
abbrev Port (m : ℕ) := Bool × ZMod m
variable {m : ℕ}

def ends (e : Edge m) : Node m × Node m :=
  if e.1 then (none, some e.2)
  else (some (false,e.2.2), some (true,e.2.2 + digit m e.2.1))

def linked (D : Set (Edge m)) :=
  ∀ F : Node m → Prop, ¬ F none →
    (∀ e ∈ D, F (ends e).1 ↔ F (ends e).2) → ∀ v, ¬ F v

def tree (D : Set (Edge m)) := linked D ∧ D.ncard = 2*m

def localType (d u : Bool) (e : Edge m) : Prop := e.1 = d → e.2.1 = u

def idx (d u : Bool) (e : Edge m) : ZMod m :=
  if d then e.2.2 + digit m (e.2.1 && !u)
  else e.2.2 - digit m (u && e.2.1)

def port (d u : Bool) (e : Edge m) : Port m :=
  (e.1, if e.1 = d then e.2.2 else idx d u e)

def zone (d u : Bool) (i : ZMod m) : Node m → Prop
  | none => False
  | some (a,z) => if d then (a ≠ u ∧ z = i) else z - digit m (u && a) = i

theorem occupied (d u : Bool) (i : ZMod m) : ∃ x, zone d u i x := by
  cases d
  · exact ⟨some (false,i),by simp [zone,digit]⟩
  exact ⟨some (!u,i),by cases u <;> simp [zone]⟩

theorem boundary (d u : Bool) (e : Edge m) (h : localType d u e) (i : ZMod m)
    (miss : port d u e ≠ (!d,i)) :
    zone d u i (ends e).1 ↔ zone d u i (ends e).2 := by
  obtain ⟨t,b,k⟩ := e
  cases d <;> cases t <;> cases u <;> cases b <;>
    simp [localType,port,idx,zone,ends,digit] at h miss ⊢ <;> assumption

theorem find {D : Set (Edge m)} (d u : Bool) (h : ∀ e ∈ D, localType d u e)
    (l : linked D) (i : ZMod m) : ∃ e ∈ D, port d u e = (!d,i) := by
  by_contra! a
  obtain ⟨x,v⟩ := occupied d u i
  exact l (zone d u i) (by simp [zone]) (fun e he => boundary d u e (h e he) i (a e he)) x v

theorem inside (d u : Bool) {D : Set (Edge m)}
    (all : ∀ j, (d,u,j) ∈ D) (F : Node m → Prop) (o : ¬F none)
    (k : ∀ e ∈ D, F (ends e).1 ↔ F (ends e).2) :
    ∀ e ∈ D, e.1 ≠ d → ¬F (some (if d then !u else false,idx d u e)) := by
  rintro ⟨t,b,i⟩ he h
  have z := k _ he
  have a (j) := k _ (all j)
  have sub := a (i-1)
  cases d <;> cases t <;> cases b <;> cases u <;>
    simp [idx,ends,digit] at h z a sub ⊢ <;> grind

theorem connected (d u : Bool) {D : Set (Edge m)}
    (all : ∀ j, (d,u,j) ∈ D) (full : ∀ j, ∃ e ∈ D, port d u e = (!d,j)) :
    linked D := by
  intro F o k
  have a (j) := k _ (all j)
  have b (j) : ¬F (some (if d then !u else false,j)) := by
    obtain ⟨e,he,g⟩ := full j
    have t : e.1 ≠ d := by
      have t := (Prod.mk.inj g).1
      exact t ▸ by simp
    have p := (Prod.mk.inj g).2
    simp only [t,↓reduceIte] at p
    rw [←p]
    exact inside d u all F o k e he t
  rintro (_|⟨x,i⟩)
  · exact o
  have sub := a (i-1)
  cases d <;> cases x <;> cases u <;> simp [ends,digit] at a b sub ⊢ <;> grind
