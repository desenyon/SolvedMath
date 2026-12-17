import FourSet

/-! Deletion of a single-successor pair preserves strong connectivity.
Express connectivity by the absence of proper closed nonempty sets. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

def Residual (r : V → V → Prop) (x y : V) : Prop :=
  ∀ S : Finset V, S.Nonempty → x ∉ S → y ∉ S →
    (∀ i ∈ S, ∀ j, r i j → j ≠ x → j ≠ y → j ∈ S) →
      ∀ t, t ≠ x → t ≠ y → t ∈ S

theorem Single.residual (h : Single r x y) (k : Packed r) : Residual r x y := by
  classical
  have f (i) : r i y ↔ i = x := h.flip k i
  intro S hs sx sy closed t tx ty
  by_contra nt
  have cut {i j} (hi : i ∈ S) (hj : j ∉ S) (jx : j ≠ x) (jy : j ≠ y) : r j i := by
    by_contra ji
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    obtain ⟨v,iv,vj⟩ := k.via (mem_neutral.mpr
      ⟨ne,fun ij => hj (closed i hi j ij jx jy),ji⟩)
    have vx : v ≠ x := by rintro rfl; exact jy ((h j).mp vj)
    have vy : v ≠ y := by rintro rfl; exact sx ((f i).mp iv ▸ hi)
    exact hj (closed v (closed i hi v iv vx vy) j vj jx jy)
  have lead (i) (hi : i ∈ S) : r i x := by
    obtain ⟨v,nv,iv⟩ := k.private_out (cut hi nt tx ty)
    by_cases e : v = x
    · exact e ▸ iv
    have vy : v ≠ y := by rintro rfl;exact sx ((f i).mp iv ▸ hi)
    exact False.elim ((mem_neutral.mp nv).2.1 (cut (closed i hi v iv e vy) nt tx ty))
  have small : S.card ≤ 1 := by
    by_contra! big
    apply sx
    apply k.prime S (subset_univ S) big _ (mem_univ x)
    intro i hi j hj v _ hv
    by_cases vx : v = x
    · subst v
      exact ⟨iff_of_true (lead i hi) (lead j hj),
        iff_of_false (k.oriented.asymmetric (lead i hi)) (k.oriented.asymmetric (lead j hj))⟩
    by_cases vy : v = y
    · subst v
      have miss (l) (hl : l ∈ S) : ¬r l y ∧ ¬r y l :=
        ⟨fun e => sx ((f l).mp e ▸ hl),fun e => k.free ⟨l,x,y,lead l hl,h.edge,e⟩⟩
      exact ⟨iff_of_false (miss i hi).1 (miss j hj).1,iff_of_false (miss i hi).2 (miss j hj).2⟩
    have vi := cut hi hv vx vy
    have vj := cut hj hv vx vy
    exact ⟨iff_of_false (k.oriented.asymmetric vi) (k.oriented.asymmetric vj),iff_of_true vi vj⟩
  obtain ⟨i,hi⟩ := hs
  have s : Single r i x := by
    intro v
    refine ⟨?_,fun e => e.symm ▸ lead i hi⟩
    intro iv
    by_contra vx
    have vy : v ≠ y := by rintro rfl;exact sx ((f i).mp iv ▸ hi)
    have e : v = i := card_le_one.mp small v (closed i hi v iv vx vy) i hi
    exact k.oriented.loopless i (e ▸ iv)
  exact s.not_single k _ h

end
end Triangle.Strict
