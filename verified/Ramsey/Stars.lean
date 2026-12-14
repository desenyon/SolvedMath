import Mathlib.Analysis.MeanInequalities
import Ramsey.Clebsch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace DoubleStar
open Finset
variable {V : Type} {t : ℕ}
def HasStar (G : Coloring V (Fin t)) (b : ℕ) :=
  ∃ (x : V) (c : Fin t) (S : Finset V),
    S.card = b+1 ∧ ∀ z ∈ S, z ≠ x ∧ G.col x z ≠ c

theorem star_upper [Fintype V] (G : Coloring V (Fin t)) (b : ℕ)
    (size : t*b < (Fintype.card V - 1)*(t-1)) : HasStar G b := by
  classical
  have hn : 0 < Fintype.card V := by
    by_contra! h; rw [show Fintype.card V = 0 by omega] at size; simp at size
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn
  let S := univ.erase x
  let A (c : Fin t) := S.filter (fun z => G.col x z ≠ c)
  have e : ∑ c, (A c).card = (Fintype.card V - 1)*(t-1) := by
    have id (i : Fin t) : (∑ c : Fin t, if i ≠ c then (1:ℕ) else 0) = t-1 := by
      rw [sum_boole,Nat.cast_id,show univ.filter (fun c => i ≠ c) = univ.erase i by
        ext j; simp [ne_comm],card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have H (c) : (A c).card = ∑ z ∈ S, if G.col x z ≠ c then (1:ℕ) else 0 := by
      simp only [sum_boole,A,Nat.cast_id]
    simp_rw [H]
    rw [sum_comm]
    simp_rw [id]; simp [S,card_erase_of_mem]
  apply Classical.byContradiction; intro h
  have l (c) : (A c).card ≤ b := by
    apply Nat.le_of_not_lt; intro hl
    obtain ⟨U,sub,card⟩ := exists_subset_card_eq (show b+1 ≤ (A c).card from hl)
    exact h ⟨x,c,U,card, fun z hz => by simpa [A,S] using sub hz⟩
  have a := sum_le_sum (s:=univ) (fun c _ => l c)
  rw [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
  exact not_lt_of_ge a size

def thirds (a : ℕ) : Coloring (Fin 3 × Fin (a+1)) (Fin 3) where
  col x y := x.1 + y.1
  symm _ _ := add_comm _ _

theorem star_lower (a : ℕ) : ¬ HasStar (thirds a) (2*a+2) := by
  rintro ⟨x,c,S,hS,H⟩
  let f : Fin (a+1) → Fin 3 × Fin (a+1) := fun j => (c-x.1,j)
  have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj e).2
  have d : Disjoint S (univ.image f) := by
    apply disjoint_left.mpr; intro z hz h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (H _ hz).2 (by simp [thirds,f,add_sub_cancel])
  have q := card_le_univ (S ∪ univ.image f)
  rw [card_union_of_disjoint d,hS,card_image_of_injective _ inj] at q
  simp at q; omega

/-- The star threshold is between 42r+4 and 42r+5 inclusive. -/
theorem star_regime (r : ℕ) (hr : 1 ≤ r) :
    Bad 3 (14*r-1) (28*r+2) (48*r) ∧
    (14*r-1)+(28*r+2)+2 < 42*r+4 ∧
    Fintype.card (Fin 3 × Fin (14*r+1)) = 42*r+3 ∧
    ¬ HasStar (thirds (14*r)) (28*r+2) ∧
    (∀ G : Coloring (Fin (42*r+5)) (Fin 3), HasStar G (28*r+2)) ∧
    42*r+5 < 48*r := by
  have p := frame_bound clebsch frame16 (3*r) (14*r-1) (28*r+2) (by simp;omega)
  refine ⟨by simpa only [Fintype.card_fin,← Nat.mul_assoc] using p,by omega,by simp;omega,?_,?_,by omega⟩
  · simpa only [← Nat.mul_assoc] using star_lower (14*r)
  · intro G; exact star_upper G _ (by simp;omega)
end DoubleStar

namespace DoubleStar
/-- The star threshold never exceeds the order of the balanced double star. -/
theorem balanced_star (t a : ℕ) (ht : 2 ≤ t) (G : Coloring (Fin (2*a+2)) (Fin t)) :
    HasStar G a := by
  apply star_upper
  rw [Fintype.card_fin]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2*a+2-1=2*a+1 by omega, show 2+u-1=u+1 by omega]
  nlinarith
end DoubleStar
