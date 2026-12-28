module
public import StarPair

@[expose] public section
namespace Independent
open Finset

abbrev Vertex := Fin 47
abbrev Edge := Fin 100
abbrev Endpoints := Edge → Vertex × Vertex

def remaining (G : Endpoints) (v : Vertex) :=
  univ.filter (fun e => (G e).1 ≠ v ∧ (G e).2 ≠ v)

def Forest (G : Endpoints) (D : Finset Edge) :=
  ∀ S : Finset Vertex, S.Nonempty →
    (D.filter fun e => (G e).1 ∈ S ∧ (G e).2 ∈ S).card < S.card

def Connected (G : Endpoints) (D : Finset Edge) (v : Vertex) :=
  ∀ S : Finset Vertex, S.Nonempty → S ⊂ univ.erase v →
    ∃ e ∈ D, ((G e).1 ∈ S ∧ (G e).2 ∉ S) ∨ ((G e).2 ∈ S ∧ (G e).1 ∉ S)

def color (G : Endpoints) (v : Vertex) (f : Edge → Bool) (b : Bool) :=
  (remaining G v).filter fun e => f e = b

def Pair (G : Endpoints) (v : Vertex) :=
  ∃ f : Edge → Bool, ∀ b, Forest G (color G v f b) ∧ Connected G (color G v f b) v

theorem ids (G : Endpoints) (v : Vertex) (f : Edge → Bool) (b : Bool) :
    color G v f b = Stars.hue (Stars.keep G v) f b := by
  ext
  simp [color,remaining,Stars.hue,Stars.keep,Stars.sub,Stars.inside,Stars.ground]

theorem forest (G : Endpoints) (D : Finset Edge) :
    Forest G D ↔ Stars.Forest G D := by
  unfold Forest Stars.Forest Stars.sub
  simp only [Stars.inSet,decide_eq_true_eq]

theorem pairs (G : Endpoints) (v : Vertex) (t : Stars.Trees G v) : Pair G v := by
  obtain ⟨f,h,k⟩ := t
  refine ⟨f,fun b => ?_⟩
  rw [ids,forest]
  exact ⟨h b,k b⟩

theorem stars :
    ∃ (G : Endpoints) (s t : Vertex), s ≠ t ∧
      (∀ e, (G e).1 ≠ (G e).2) ∧
      (∀ a b, G a = G b ∨ G a = (G b).swap → a = b) ∧
      Pair G s ∧ Pair G t ∧
      ¬∃ f : Edge → Bool, ∀ b, Forest G (color G s f b) ∧ Forest G (color G t f b) := by
  refine ⟨Stars.G,Stars.s,Stars.t,by decide,Stars.simple.1,Stars.simple.2,
    pairs _ _ Stars.L.trees,pairs _ _ Stars.R.trees,?_⟩
  rintro ⟨f,h⟩
  simp only [ids,forest] at h
  exact Stars.impossible f (fun b => (h b).1) (fun b => (h b).2)
