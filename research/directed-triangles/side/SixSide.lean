import LabelFive
import Catalog

/-! Rule out exactly five vertices on either side, without any
upper bound on the other side. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

theorem Single.not_five (h : Single r x y) (k : Packed r) :
    (firstNeighbors r y).card ≠ 5 := by
  intro n
  obtain ⟨u,v,w,z,t,e,uw,vw,vu,tz⟩ := Five.choose_labels h k n
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  have b := Five.place h k l n e uw vw vu tz
  exact Five.all_faces _ _ _ _ _ _ _ _ b

theorem Single.six_out (h : Single r x y) (k : Packed r) :
    6 ≤ (firstNeighbors r y).card := by
  have := h.five_out k
  have := h.not_five k
  omega

theorem Single.six_in (h : Single r x y) (k : Packed r) :
    6 ≤ (incoming r x).card := (h.flip k).six_out k.reverse

theorem Single.fourteen (h : Single r x y) (k : Packed r) : 14 ≤ Fintype.card V := by
  have m := h.six_out k
  have n := h.six_in k
  have e : firstNeighbors r y = neutral r x := by ext i;rw [mem_firstNeighbors,h.targets k]
  rw [e] at m
  have p := Triangle.partition k.oriented x
  have := k.good.out x
  omega

theorem Packed.through_thirteen (k : Packed r) (small : Fintype.card V ≤ 13) :
    Branches r := by
  intro v u
  by_contra! hn
  obtain ⟨t,ht⟩ := card_pos.mp (k.good.out v)
  have vt := mem_firstNeighbors.mp ht
  have s : Single r v u := fun i => ⟨hn i,fun e => by rw [e,← hn t vt];exact vt⟩
  have := s.fourteen k
  omega

structure SideLimits (r : V → V → Prop) : Prop extends MergeLimits r where
  both : Fintype.card V ≤ 13 → Branches r
  six : ∀ {x y}, Single r x y → 6 ≤ (firstNeighbors r y).card ∧ 6 ≤ (incoming r x).card
  order : ∀ {x y}, Single r x y → 14 ≤ Fintype.card V

theorem Packed.side_limits [Nonempty V] (k : Packed r) : SideLimits r :=
  ⟨k.merge_limits,k.through_thirteen,fun h => ⟨h.six_out k,h.six_in k⟩,fun h => h.fourteen k⟩

end
end Triangle.Strict
