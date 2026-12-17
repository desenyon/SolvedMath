import Descent.Active

/-! State the remaining cases using only structural conditions.
Neither definition requires triangle-freeness. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {r : V → V → Prop} {d : ℕ}

structure PrimePattern (r : V → V → Prop) (S : Finset V) : Prop where
  size : 8 ≤ S.card
  prime : PrimeSet r S
  shortcut : HasShortcut r S
  squares : Squares r S
  paths : ∀ x ∈ S, ∀ y ∈ S, y ∈ neutral r x → ∃ u ∈ S, r x u ∧ r u y
  cover : ∀ x ∈ S, ∃ y ∈ S, r y x
  weights : ∃ q : V → ℤ, (∀ x ∈ S, 0 < q x) ∧
    ∀ x ∈ S, ∑ u ∈ absent r S x, q u ≤ ∑ u ∈ leftRows r S x, q u
  out_fork : ¬OutTournaments r S
  in_fork : ¬∀ x ∈ S, CompleteOn r (leftRows r S x)

/-- These alternatives are mutually exclusive. -/
def Alternatives (r : V → V → Prop) (d : ℕ) : Prop :=
  (∃ x, 2*d+(incoming r x).card+2 ≤ Fintype.card V) ∨
  ((∀ x, Fintype.card V ≤ 2*d+(incoming r x).card+1) ∧
    ∃ S ⊆ boundaryRows r d, PrimePattern r S)

theorem Obstruction.alternatives (k : Obstruction r d) : Alternatives r d := by
  by_cases hi : ∀ x, Fintype.card V ≤ 2*d+(incoming r x).card+1
  · obtain ⟨T,hs,_,_,S,sub,sz,l,_⟩ := k.prime_rows hi
    refine .inr ⟨hi,S,sub.trans hs,sz,l.prime,l.shortcut,l.sq,l.via,l.cover,?_,
      l.out_fork,l.in_fork⟩
    obtain ⟨q,hp,hq⟩ := l.weights
    refine ⟨q,hp,?_⟩
    intro x hx
    have e := hq x hx
    simp only [entry,mark,blank,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      ← sum_filter,sub_nonneg] at e
    exact e
  push Not at hi
  obtain ⟨x,hx⟩ := hi
  exact .inl ⟨x,by omega⟩

theorem triangle_or_smaller (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ x, Fintype.card V ≤ 2*d+(incoming r x).card+1)
    (hp : ∀ S ⊆ boundaryRows r d, ¬PrimePattern r S) : HasTriangle r ∨ Smaller r := by
  by_contra h
  have k : Obstruction r d := ⟨hr,(not_or.mp h).1,hn,ho,(not_or.mp h).2⟩
  rcases k.alternatives with ⟨u,hu⟩ | ⟨_,S,hs,hS⟩
  · have := hi u
    omega
  exact hp S hs hS

theorem triangle_or_smaller_of_seven (hr : IsOriented r) (hn : Fintype.card V ≤ 3*d)
    (ho : ∀ v, d ≤ (firstNeighbors r v).card)
    (hi : ∀ x, Fintype.card V ≤ 2*d+(incoming r x).card+1)
    (hs : (boundaryRows r d).card ≤ 7) : HasTriangle r ∨ Smaller r :=
  triangle_or_smaller hr hn ho hi fun _ h p => by
    have := (p.size.trans (card_le_card h)).trans hs
    omega

end
end Triangle
