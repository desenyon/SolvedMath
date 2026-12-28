module
public import N.Edges

@[expose] public section
namespace Stars
open Finset

def tail (r : E → Bool) (e : E) : V := if r e then (G e).2 else (G e).1
def dst (r : E → Bool) (e : E) : V := if r e then (G e).1 else (G e).2

theorem verify (v : V) (f r : E → Bool) (h : Bool → V → ℕ) (back : Bool → V → E)
    (n : (keep G v).card = 90)
    (p : ∀ e : E, (G e).1 ≠ v → (G e).2 ≠ v →
      back (f e) (tail r e) = e ∧ h (f e) (dst r e) < h (f e) (tail r e)) :
    Trees G v := by
  have cert (b : Bool) (e : E) (m : e ∈ hue (keep G v) f b) :
      back b (tail r e) = e ∧ h b (dst r e) < h b (tail r e) := by
    obtain ⟨j,rfl⟩ := mem_filter.mp m
    have u := inside.mp (mem_filter.mp j).2
    exact p e (mem_erase.mp u.1).1 (mem_erase.mp u.2).1
  have a : Valid G v f := by
    intro b U u
    obtain ⟨x,xu,l⟩ := exists_min_image U (h b) u
    have q : (sub G U (hue (keep G v) f b)).card ≤ (U.erase x).card := by
      apply card_le_card_of_injOn (tail r)
      · intro e m
        obtain ⟨y,z⟩ := mem_filter.mp m
        have j := inside.mp z
        have k : tail r e ∈ U ∧ dst r e ∈ U := by
          unfold tail dst
          split <;> tauto
        refine mem_erase.mpr ⟨?_,k.1⟩
        intro t
        have o := (cert b e y).2
        rw [t] at o
        exact o.not_ge (l _ k.2)
      intro e j i k t
      exact (cert b e (mem_filter.mp j).1).1.symm.trans
        ((congrArg (back b) t).trans (cert b i (mem_filter.mp k).1).1)
    have w := card_erase_add_one xu
    omega
  refine ⟨f,a,fun b => spanning (a b) (filter_subset _ _) ?_⟩
  have w : (ground v).card = 46 := by
    have j := card_erase_add_one (mem_univ v)
    rw [card_univ,Fintype.card_fin] at j
    exact Nat.add_right_cancel j
  have k : sub G (ground v) (keep G v) = keep G v := by
    ext
    simp [keep,sub]
  have u := balance a (ground v) (card_pos.mp (by omega)) (by rw [k,n,w]) b
  rwa [k] at u
