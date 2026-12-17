import Descent.Eight

/-! Minimum order is used only via proper induced subsets. When n is
strictly below 3d, every pair has a common predecessor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S T U D : Finset V}
  {g f : V → V} {d : ℕ} {x y z w : V}


structure Obstruction (r : V → V → Prop) (d : ℕ) : Prop where
  oriented : IsOriented r
  free : ¬HasTriangle r
  order : Fintype.card V ≤ 3*d
  out : ∀ v, d ≤ (firstNeighbors r v).card
  minimal : ¬Smaller r

namespace Obstruction
variable [Nonempty V] (k : Obstruction r d)
include k

theorem four : 4 ≤ Fintype.card V := by
  have := d_ge_two k.oriented k.free k.order k.out
  exact at_least_four k.oriented k.free (fun u => by have := k.out u;omega)

omit [Nonempty V] in
theorem connected : Irreducible r := by
  intro H he hc
  by_contra hn
  apply k.minimal
  refine ⟨H,he,hn,?_⟩
  intro x hx
  have h : firstNeighbors r x ⊆ rightRows r H x := by
    intro y hy
    have e := mem_firstNeighbors.mp hy
    exact mem_right.mpr ⟨hc hx e,e⟩
  have := (k.out x).trans (card_le_card h)
  have := k.order
  have := card_le_univ H
  omega

omit [Nonempty V] in
theorem deletion (hne : D.Nonempty) (hs : D.card < Fintype.card V)
    (le : Fintype.card V + 3 ≤ 3*d + D.card) :
    ∃ u ∉ D, 2 ≤ (rightRows r D u).card := by
  classical
  let X := univ \ D
  have hsz : X.card = Fintype.card V - D.card := by
    rw [show X = univ \ D from rfl,card_sdiff_of_subset (subset_univ D),card_univ]
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hn : X ≠ univ := by
    intro he
    have := card_pos.mpr hne
    rw [he,card_univ] at hsz
    omega
  by_contra! h
  apply k.minimal
  refine ⟨X,hx,hn,?_⟩
  intro v hv
  have hsub : firstNeighbors r v ⊆ rightRows r X v ∪ rightRows r D v := by
    intro u hu
    have e := mem_firstNeighbors.mp hu
    by_cases k : u ∈ D
    · exact mem_union.mpr (.inr (mem_right.mpr ⟨k,e⟩))
    exact mem_union.mpr (.inl (mem_right.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,k⟩,e⟩))
  have := (k.out v).trans ((card_le_card hsub).trans (card_union_le _ _))
  have := h v (mem_sdiff.mp hv).2
  omega

theorem close : 3*d ≤ Fintype.card V + 1 := by
  classical
  by_contra hn
  let x := Classical.arbitrary V
  have he : ({x} : Finset V).card = 1 := card_singleton x
  obtain ⟨u,_,h⟩ := k.deletion (singleton_nonempty x) (by have := k.four;omega) (by omega)
  have := card_le_card (show rightRows r {x} u ⊆ {x} from fun _ hu => (mem_right.mp hu).1)
  omega

theorem predecessor (hl : Fintype.card V < 3*d) (hne : x ≠ y) :
    ∃ u, r u x ∧ r u y := by
  classical
  have he : ({x,y} : Finset V).card = 2 := by simp [hne]
  obtain ⟨u,_,h⟩ := k.deletion (show ({x,y} : Finset V).Nonempty from ⟨x,by simp⟩)
    (by have := k.four;omega) (by omega)
  have e : rightRows r {x,y} u = {x,y} := eq_of_subset_of_card_le
    (fun _ hu => (mem_right.mp hu).1) (he.le.trans h)
  exact ⟨u,(mem_right.mp (show x ∈ rightRows r {x,y} u by rw [e];simp)).2,
    (mem_right.mp (show y ∈ rightRows r {x,y} u by rw [e];simp)).2⟩

end Obstruction

end
end Triangle
