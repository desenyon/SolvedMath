import Chart

/-! Semantic justification of the finite diagram filters and relabelings. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ} {g : Diagram}

def live (g : Diagram) (i : K) : Bool := someBit (g i)

def away (g : Diagram) (i : K) : Bool :=
  live g i && every fun j => !g i j || live g j

def possible (g : Diagram) : Bool :=
  (every fun i => every fun j => !g i j || every fun k => !g j k || !g k i) &&
  (every (live g) || someBit fun i => away g i && someBit fun j => decide (i ≠ j) && away g j)

def presents (g h : Diagram) (f : K → K) :=
  (every fun i => someBit fun j => decide (f j = i)) &&
  every fun i => every fun j => decide (h i j = g (f i) (f j))

namespace Problem
variable (b : Problem r x y p q a g)

theorem live_iff (i : K) : live g i = true ↔ b.atV i ∉ sinks r y := by
  rw [live,someBit_iff,mem_sinks,not_and]
  constructor
  · rintro ⟨j,e⟩ _ no
    exact no ⟨_,b.member j,(b.edges i j).mp e⟩
  intro n
  obtain ⟨u,yu,iu⟩ := not_not.mp (n (b.member i))
  obtain ⟨j,rfl⟩ := (b.onto u).mp yu
  exact ⟨j,(b.edges i j).mpr iu⟩

theorem away_of_outside (i : K) (h : Outside r x y (sinks r y) (b.atV i)) : away g i = true := by
  rw [away,Bool.and_eq_true,every_iff]
  refine ⟨(b.live_iff i).mpr (fun t => (h.2.2 _ t).1 rfl),?_⟩
  intro j
  rw [Bool.or_eq_true,b.live_iff]
  by_cases e : g i j = true
  · exact .inr (fun t => (h.2.2 _ t).2 ((b.edges i j).mp e))
  exact .inl (by simp [e])

include b in
theorem passes_filter : possible g = true := by
  rw [possible,Bool.and_eq_true,every_iff,Bool.or_eq_true,every_iff,someBit_iff]
  constructor
  · intro i
    rw [every_iff]
    intro j
    by_cases e : g i j = true
    · rw [e,Bool.not_true,Bool.false_or,every_iff]
      intro k
      by_cases t : g j k = true
      · have n : ¬g k i = true := fun u => b.pack.free
          ⟨_,_,_,(b.edges _ _).mp e,(b.edges _ _).mp t,(b.edges _ _).mp u⟩
        simp [n]
      simp [t]
    simp [e]
  by_cases ne : (sinks r y).Nonempty
  · obtain ⟨u,v,hu,hv,n⟩ := b.one.two_away b.pack ne
    obtain ⟨i,rfl⟩ := (b.onto u).mp hu.1
    obtain ⟨j,rfl⟩ := (b.onto v).mp hv.1
    right
    simp only [Bool.and_eq_true,someBit_iff,decide_eq_true_eq]
    exact ⟨i,b.away_of_outside i hu,j,fun h => n (congrArg b.atV h),b.away_of_outside j hv⟩
  exact .inl fun i => (b.live_iff i).mpr fun t => ne ⟨_,t⟩

def relabel {h : Diagram} {f : K → K} (pr : presents g h f = true) : Problem r x y p q a h := by
  simp only [presents,Bool.and_eq_true,every_iff,someBit_iff,decide_eq_true_eq] at pr
  have ontoF : Function.Surjective f := pr.1
  have injF : Function.Injective f := Finite.injective_iff_surjective.mpr ontoF
  refine ⟨⟨fun i => b.atV (f i),b.inj.comp injF,?_,?_⟩,b.one,b.pack,b.lev⟩
  · intro v
    rw [b.onto]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := ontoF i
      exact ⟨j,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  intro i j
  rw [pr.2 i j]
  exact b.edges _ _

end Problem
end
end Triangle.Strict.Five
