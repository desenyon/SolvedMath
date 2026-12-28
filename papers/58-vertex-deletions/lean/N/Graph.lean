module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Stars
open Finset

abbrev V := Fin 47
abbrev E := Fin 100
abbrev I := Fin 5
abbrev Graph := E → V × V

def inSet (G : Graph) (U : Finset V) (e : E) : Bool :=
  decide ((G e).1 ∈ U ∧ (G e).2 ∈ U)
def sub (G : Graph) (U : Finset V) (D : Finset E) := D.filter (fun e => inSet G U e)
def ground (v : V) := univ.erase v
def keep (G : Graph) (v : V) := sub G (ground v) univ
def hue (D : Finset E) (f : E → Bool) (b : Bool) := D.filter (fun e => f e = b)
def Forest (G : Graph) (D : Finset E) :=
  ∀ U : Finset V, U.Nonempty → (sub G U D).card < U.card
def Valid (G : Graph) (v : V) (f : E → Bool) :=
  ∀ b, Forest G (hue (keep G v) f b)
def Cross (G : Graph) (D : Finset E) (v : V) :=
  ∀ U : Finset V, U.Nonempty → U ⊂ ground v → ∃ e ∈ D,
    ((G e).1 ∈ U ∧ (G e).2 ∉ U) ∨ ((G e).2 ∈ U ∧ (G e).1 ∉ U)
def Trees (G : Graph) (v : V) :=
  ∃ f : E → Bool, Valid G v f ∧ ∀ b, Cross G (hue (keep G v) f b) v

theorem inside {G : Graph} {U : Finset V} {e : E} :
    inSet G U e ↔ (G e).1 ∈ U ∧ (G e).2 ∈ U := by simp [inSet]

theorem through (G : Graph) (U : Finset V) (D : Finset E) (f : E → Bool) (b : Bool) :
    sub G U (hue D f b) = hue (sub G U D) f b := by
  ext; simp [sub,hue,and_assoc,and_comm]

theorem count (D : Finset E) (f : E → Bool) (b : Bool) :
    (hue D f b).card + (hue D f (!b)).card = D.card := by
  unfold hue
  rw [←card_filter_add_card_filter_not (s := D) (fun e => f e = b)]
  congr 2
  ext e
  simp only [mem_filter]
  cases f e <;> cases b <;> simp

theorem balance {G : Graph} {D : Finset E} {f : E → Bool} (p : ∀ b, Forest G (hue D f b))
    (U : Finset V) (h : U.Nonempty)
    (t : (sub G U D).card + 2 = 2*U.card) (b : Bool) :
    (hue (sub G U D) f b).card + 1 = U.card := by
  have l := p b U h
  have r := p (!b) U h
  rw [through] at l r
  have z := count (sub G U D) f b
  omega

theorem spanning {G : Graph} {v : V} {D : Finset E} (h : Forest G D)
    (p : D ⊆ keep G v) (c : D.card + 1 = (ground v).card) :
    Cross G D v := by
  intro U n u
  by_contra! z
  let W := ground v \ U
  have l := h U n
  have r := h W (sdiff_nonempty.mpr u.2)
  have k : D ⊆ sub G U D ∪ sub G W D := by
    intro e he
    have j := inside.mp (mem_filter.mp (p he)).2
    have g := z e he
    simp only [sub,mem_union,mem_filter,inside,W,mem_sdiff]
    tauto
  have d := (card_le_card k).trans (card_union_le _ _)
  have w : W.card = (ground v).card - U.card := card_sdiff_of_subset u.1
  omega
