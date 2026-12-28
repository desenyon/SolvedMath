module
public import N.SideL
public import N.SideR

@[expose] public section
namespace Stars
open Finset

variable {f : E → Bool} {v : V}

theorem connected (h : Valid G v f) (n : (keep G v).card = 90) (b : Bool) :
    Cross G (hue (keep G v) f b) v := by
  have w : (ground v).card = 46 := by
    have j := card_erase_add_one (mem_univ v)
    rw [card_univ,Fintype.card_fin] at j
    exact Nat.add_right_cancel j
  have k : sub G (ground v) (keep G v) = keep G v := by
    ext; simp [keep,sub]
  have u := balance h (ground v) (card_pos.mp (by omega)) (by rw [k,n,w]) b
  rw [k] at u
  exact spanning (h b) (filter_subset _ _) u

def Test (v : V) (a b : E) (U : Finset V) :=
  U.Nonempty ∧ U ⊂ ground v ∧
  ∀ e, (G e).1 ≠ v → (G e).2 ≠ v →
    (((G e).1 ∈ U ∧ (G e).2 ∉ U) ∨ ((G e).2 ∈ U ∧ (G e).1 ∉ U)) → e = a ∨ e = b

theorem opposite (h : Valid G v f) (n : (keep G v).card = 90)
    {a b : E} {U} (p : Test v a b U) : f a ≠ f b := by
  obtain ⟨e,i,k⟩ := connected h n (!f a) U p.1 p.2.1
  obtain ⟨d,l⟩ := mem_filter.mp i
  have u := inside.mp (mem_filter.mp d).2
  have j := p.2.2 e (mem_erase.mp u.1).1 (mem_erase.mp u.2).1 k
  intro eq
  have m : f e = f a := j.elim (fun r => congrArg f r) (fun r => (congrArg f r).trans eq.symm)
  rw [m] at l
  cases p : f a <;> rw [p] at l <;> contradiction

theorem outside (a : Valid G s f) (b : Valid G t f) (i : I) : f (left i) = f (right i) := by
  have l : ∀ j, Test s (left j) (mid j) (group j false) := by unfold Test; decide +kernel
  have r : ∀ j, Test t (right j) (mid j) (group j true) := by unfold Test; decide +kernel
  have x := opposite a L.size (l i)
  have y := opposite b R.size (r i)
  cases q : f (mid i) <;> rw [q] at x y <;> simp_all
