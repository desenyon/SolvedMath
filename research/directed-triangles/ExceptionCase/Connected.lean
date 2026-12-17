import ExceptionCase.Core
/-! If the two sides have no edges between them, each pair across the cut
supplies a nonnegative score on the tight vertices, and some pair gives a
strict gain at each such vertex. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

theorem score_sum {α : Type*} (r : V → V → Prop) (v : V) (s : Finset α) (f : α → V → ℤ) :
    score r v (∑ a ∈ s, f a) = ∑ a ∈ s, score r v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [score]
  | @insert a s ha ih => rw [sum_insert ha,score_add,ih,sum_insert ha]

/-- The graph on tight vertices is connected after forgetting the directions.
Here the cut is described by two covering sets. -/
theorem tight_connected [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hb : ∀ u, (neutral r u).card ≤ (firstNeighbors r u).card)
    {A B : Finset V} (ha : A.Nonempty) (hb' : B.Nonempty)
    (hcov : ∀ v, Tight r v → v ∈ A ∨ v ∈ B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, b ∈ neutral r a) : False := by
  classical
  let f := fun p : V × V => atom p.1 (-1) + atom p.2 (-1)
  obtain ⟨v,hv,h⟩ := signed_witness hr ht hb (∑ p ∈ A ×ˢ B, f p)
  rw [score_sum] at h
  have hle (u : V) : entry r v u ≤ 1 := by
    have := bounds r v u
    unfold entry
    omega
  have hzero : entry r v v = 0 := by simp [entry,mark,blank,hr.loopless v]
  have hn (a b : V) (h : b ∈ neutral r a) : entry r a b = -1 ∧ entry r b a = -1 := by
    obtain ⟨he,h₁,h₂⟩ := mem_neutral.mp h
    simp [entry,mark,blank,h₁,h₂,he,Ne.symm he]
  have hpair (p : V × V) : score r v (f p) = -(entry r v p.1) - entry r v p.2 := by
    simp [f,score_add,score_atom,sub_eq_add_neg]
  suffices 0 < ∑ p ∈ A ×ˢ B, score r v (f p) from (not_lt_of_ge h) this
  apply sum_pos'
  · rintro ⟨a,b⟩ hp
    rw [hpair]
    obtain ⟨haa,hbb⟩ := mem_product.mp hp
    rcases hcov v hv with hva | hvb
    · have := (hn v b (hcross _ hva _ hbb)).1
      have := hle a
      simp only
      omega
    · have := (hn a v (hcross _ haa _ hvb)).2
      have := hle b
      simp only
      omega
  rcases hcov v hv with hva | hvb
  · obtain ⟨b,hbb⟩ := hb'
    refine ⟨(v,b),mem_product.mpr ⟨hva,hbb⟩,?_⟩
    rw [hpair]
    simp [(hn _ _ (hcross _ hva _ hbb)).1,hzero]
  obtain ⟨a,haa⟩ := ha
  refine ⟨(a,v),mem_product.mpr ⟨haa,hvb⟩,?_⟩
  rw [hpair]
  simp [(hn _ _ (hcross _ haa _ hvb)).2,hzero]

end
end Triangle
