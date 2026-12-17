import Circle

/-! An exact finite realization of strict weighted feasibility.
No approximation or supremum argument is needed. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem copies_count (hr : IsOriented r) (w : V → ℕ) (a : Copies w) :
    3*(∑ y ∈ firstNeighbors r a.1, w y) + (w a.1-1) ≤
      (firstNeighbors (copiesRel r w) a).card := by
  classical
  let B := (firstNeighbors r a.1).sigma (fun y => (univ : Finset (Fin (3*w y))))
  obtain ⟨S,hs,step⟩ := step_count a.2
  let f := fun i : Fin (3*w a.1) => (⟨a.1,i⟩ : Copies w)
  have inj : Function.Injective f := by
    intro i j e
    simpa [f] using e
  have dis : Disjoint B (S.image f) := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv'
    exact hr.loopless _ (mem_firstNeighbors.mp (mem_sigma.mp hv).1)
  have sub : B ∪ S.image f ⊆ firstNeighbors (copiesRel r w) a := by
    intro v hv
    apply mem_firstNeighbors.mpr
    rcases mem_union.mp hv with h|h
    · exact .inl (mem_firstNeighbors.mp (mem_sigma.mp h).1)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact .inr ⟨rfl,step i hi⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,hs] at c
  simpa [B,card_sigma,← mul_sum] using c

theorem realize [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r) (h : Feasible r) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (s : W → W → Prop),
      IsOriented s ∧ ¬HasTriangle s ∧
        ∀ u, Fintype.card W ≤ 3 * (firstNeighbors s u).card := by
  classical
  obtain ⟨p,hp,hm⟩ := h
  let w := fun v => (p v).toNat
  have hw (v) : 0 < w v := by unfold w; have := hp v; omega
  let x := Classical.arbitrary V
  let : Nonempty (Copies w) := ⟨⟨x,⟨0,by have := hw x;omega⟩⟩⟩
  refine ⟨Copies w,inferInstance,inferInstance,copiesRel r w,copies_oriented hr,
    copies_free hr ht,?_⟩
  intro a
  have lt := hm a.1
  rw [formula] at lt
  have eq (T : Finset V) : ((∑ y ∈ T, w y : ℕ) : ℤ) = ∑ y ∈ T, p y := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun v _ => Int.toNat_of_nonneg (hp v).le
  rw [← eq,← eq] at lt
  have ha : (w a.1 : ℤ) = p a.1 := Int.toNat_of_nonneg (hp a.1).le
  have := copies_count hr w a
  have := hw a.1
  simp only [Copies,Fintype.card_sigma,Fintype.card_fin,← mul_sum]
  omega

def WeightedCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    IsOriented r → Feasible r → HasTriangle r

theorem triangle_iff_weighted : TriangleCase ↔ WeightedCase := by
  constructor
  · intro h V _ _ r hr hf
    by_contra ht
    obtain ⟨W,fw,nw,s,hs,hs',ho⟩ := realize hr ht hf
    exact hs' (h W s hs ho)
  exact fun h V _ _ r hr ho => h V r hr (uniform ho)

end
end Triangle.Strict
