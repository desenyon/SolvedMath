import WideCase

/-! Use a cross edge and its two-step continuation. No classification
of the possible internal orientations on the two sides is required. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Tenth
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}

theorem thin (k : Packed r) (n : Fintype.card V = 10)
    (h : Single r x y) : Nonempty Thin := by
  have su : firstNeighbors r y = neutral r x := by ext i; rw [mem_firstNeighbors,h.targets k]
  have bound := h.four_out k
  have low := h.four_in k
  have p := Triangle.partition k.oriented x
  rw [← su] at p
  have := k.good.out x
  have u4 : (firstNeighbors r y).card = 4 := by omega
  have l4 : (incoming r x).card = 4 := by omega
  obtain ⟨i,a,b,c,ix,ia,ya,yb,yc,ab,bc,_⟩ := h.escape k
  have sub : ({a,b,c} : Finset V) ⊆ firstNeighbors r y := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    apply mem_firstNeighbors.mpr
    rcases ht with rfl|rfl|rfl <;> assumption
  have size : ({a,b,c} : Finset V).card = 3 := by
    simp [different k.oriented ab,apart k.oriented ab bc,different k.oriented bc]
  obtain ⟨d,e⟩ := card_eq_one.mp (show (firstNeighbors r y \ {a,b,c}).card = 1 by
    rw [card_sdiff_of_subset sub,u4,size])
  have yd : r y d := mem_firstNeighbors.mp (mem_sdiff.mp
    (show d ∈ firstNeighbors r y \ {a,b,c} by rw [e];simp)).1
  have hi := mem_incoming.mpr ix
  obtain ⟨j,t,z,m,tj,zj,zt⟩ := sort3 k ((incoming r x).erase i)
    (by rw [card_erase_of_mem hi,l4])
  have lowEdge (v) (hv : v ∈ ({j,t,z} : Finset V)) : r v x :=
    mem_incoming.mp (mem_of_mem_erase (m.symm ▸ hv : v ∈ (incoming r x).erase i))
  let l : ℕ → V
    | 0 => x
    | 1 => y
    | 2 => a
    | 3 => b
    | 4 => c
    | 5 => d
    | 6 => i
    | 7 => j
    | 8 => t
    | _ => z
  refine ⟨⟨⟨V,inferInstance,r,k,n,l,?_⟩,h,ya,yb,yc,yd,ix,lowEdge j (by simp),
    lowEdge t (by simp),lowEdge z (by simp),ia,ab,bc,tj,zj,zt⟩⟩
  change ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = i ∨ v = j ∨ v = t ∨ v = z
  intro v
  by_cases vx : v = x
  · exact .inl vx
  by_cases xv : r x v
  · exact .inr (.inl ((h v).mp xv))
  by_cases f : r v x
  · have hv : v ∈ insert i ({j,t,z} : Finset V) := by
      rw [← m,insert_erase hi]
      exact mem_incoming.mpr f
    simp only [mem_insert,mem_singleton] at hv
    exact .inr (.inr (.inr (.inr (.inr (.inr hv)))))
  have ev : v ∈ firstNeighbors r y := su.symm ▸ mem_neutral.mpr ⟨vx,xv,f⟩
  by_cases q : v ∈ ({a,b,c} : Finset V)
  · simp only [mem_insert,mem_singleton] at q
    rcases q with q|q|q <;> simp [q]
  have w : v ∈ firstNeighbors r y \ {a,b,c} := mem_sdiff.mpr ⟨ev,q⟩
  rw [e,mem_singleton] at w
  simp [w]

end
end Triangle.Strict.Tenth
