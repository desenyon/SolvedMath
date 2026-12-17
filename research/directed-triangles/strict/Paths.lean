import Levels

/-! No predecessor set can be swallowed by another. This follows
by testing the difference of two unit vectors. A missing arc is
blocked by a two-step path, so every arc lies on a four-cycle. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

theorem Feasible.out (h : Feasible r) (x : V) : 0 < (firstNeighbors r x).card := by
  classical
  obtain ⟨w,hp,he⟩ := h
  have hu : w x ≤ ∑ v, w v := single_le_sum (fun i _ => (hp i).le) (mem_univ x)
  by_contra! hn
  have := he x
  rw [formula,card_eq_zero.mp (by omega : (firstNeighbors r x).card = 0),sum_empty] at this
  omega

theorem Reflects.private_in (h : Reflects r) (hr : IsOriented r) (e : r x y) :
    ∃ u, r u x ∧ ¬r u y := by
  classical
  by_contra! hn
  let w := fun i => 1 * atom y 1 i + (-1) * atom x 1 i
  have a (v) : 0 ≤ evalRow r w v := by
    unfold w
    rw [combine,test,test]
    have ne := different hr e
    by_cases t : v = x
    · subst v
      rw [diag hr,off ne,marked.mpr e]
      decide
    by_cases s : v = y
    · subst v
      rw [diag hr,off ne.symm,missed.mpr (hr.asymmetric e)]
      decide
    rw [off t,off s]
    by_cases k : r v x
    · rw [marked.mpr (hn _ k),marked.mpr k]
      decide
    rw [missed.mpr k]
    have := (bounds r v y).1
    omega
  have := h w a x
  simp [w,atom,(different hr e).symm] at this

theorem Packed.via (k : Packed r) (hy : y ∈ neutral r x) : ∃ u, r x u ∧ r u y := by
  classical
  have hr := k.oriented
  have ht := k.free
  obtain ⟨hne,hnab,hnba⟩ := mem_neutral.mp (neutral_swap hy)
  by_contra hno
  let s : V → V → Prop := fun u v => r u v ∨ (u = y ∧ v = x)
  have hs : IsOriented s := by
    apply IsOriented.of_asymmetric
    rintro u v (h|⟨rfl,rfl⟩) (h'|⟨he,hf⟩)
    · exact hr.asymmetric h h'
    · exact hnba (by subst y x;exact h)
    · exact hnba h'
    · exact hne he
  have hts : ¬HasTriangle s := by
    rintro ⟨i,j,l,hij,hjl,hli⟩
    have old {u v w : V} (huv : s u v) (hvw : s v w) (hwu : s w u) : r u v := by
      rcases huv with h|⟨rfl,rfl⟩
      · exact h
      exact False.elim (hno ⟨w,hvw.resolve_right (fun h => hne h.1),
        hwu.resolve_right (fun h => hne h.2.symm)⟩)
    exact ht ⟨i,j,l,old hij hjl hli,old hjl hli hij,old hli hij hjl⟩
  have hf : Feasible s := by
    obtain ⟨w,hp,hm⟩ := k.good
    refine ⟨w,hp,?_⟩
    intro i
    have a := hm i
    have b : firstNeighbors r i ⊆ firstNeighbors s i :=
      fun _ h => mem_firstNeighbors.mpr (.inl (mem_firstNeighbors.mp h))
    have := sum_le_sum_of_subset_of_nonneg b (f := w) (fun v _ _ => (hp v).le)
    rw [formula] at a ⊢
    omega
  exact hnab (k.full s ⟨hs,hts,hf⟩ (fun _ _ h => .inl h) _ _ (.inr ⟨rfl,rfl⟩))

theorem Packed.paths (k : Packed r) : SquarePaths r univ := by
  refine ⟨k.oriented,k.free,?_,?_⟩
  · intro x _ y _ e
    obtain ⟨u,ux,nu⟩ := k.reflects.private_in k.oriented e
    have ne := (two_steps k.oriented k.free ux e).resolve_left nu
    obtain ⟨v,yv,vu⟩ := k.via (neutral_swap ne)
    exact ⟨v,mem_univ _,u,mem_univ _,yv,vu,ux⟩
  intro x _ y _ ne
  obtain ⟨u,h⟩ := k.via ne
  exact ⟨u,mem_univ _,h⟩

end
end Triangle.Strict
