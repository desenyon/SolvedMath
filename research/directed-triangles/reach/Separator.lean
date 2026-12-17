import Reach

/-! A directed separation forces a large common weight on the
deleted set, or a large distance between the two level vectors. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}
  {B S T : Finset V}

def toll (p q : V → ℤ) (B : Finset V) :=
  2*(weight p B + weight q B) + weight (fun i => min (p i) (q i)) B

theorem Levels.load (l : Levels r p q a)
    (ds : Disjoint S B) (dt : Disjoint T B) (st : Disjoint S T) :
    (∑ i, p i) + 2*a ≤ dist p q + toll p q B + deficit p a B S + deficit q a B T := by
  have mass :
      weight p S + weight q T + weight (fun i => max (p i) (q i)) B ≤
      (∑ i, p i) + dist p q := by
    have e : (∑ i, p i) + dist p q = ∑ i, max (p i) (q i) := by
      unfold dist rise
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by omega
    rw [e]
    have j : Disjoint (S ∪ T) B := disjoint_union_left.mpr ⟨ds,dt⟩
    have h := weight_mono (p := fun i => max (p i) (q i))
      (fun i => (l.left i).le.trans (le_max_left _ _)) (subset_univ (S ∪ T ∪ B))
    unfold weight at *
    rw [sum_union j,sum_union st] at h
    exact le_trans (add_le_add_left (add_le_add (sum_le_sum fun _ _ => le_max_left _ _)
      (sum_le_sum fun _ _ => le_max_right _ _)) _) h
  have h : weight (fun i => max (p i) (q i)) B + weight (fun i => min (p i) (q i)) B =
      weight p B + weight q B := by
    unfold weight
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have := l.same
  unfold toll deficit
  omega

/-- B separates two nonempty sides, with no edge from S to T. -/
theorem Levels.separator (l : Levels r p q a) (k : Packed r)
    (ns : S.Nonempty) (nt : T.Nonempty) (ds : Disjoint S B) (dt : Disjoint T B)
    (st : Disjoint S T) (cover : ∀ i, i ∈ S ∨ i ∈ T ∨ i ∈ B)
    (cut : ∀ i ∈ S, ∀ j ∈ T, ¬r i j) :
    (∑ i, p i) + 2*a ≤ dist p q + toll p q B := by
  have se : S ≠ univ := by
    obtain ⟨t,ht⟩ := nt
    exact fun e => disjoint_left.mp st (e.symm ▸ mem_univ _) ht
  have te : T ≠ univ := by
    obtain ⟨s,hs⟩ := ns
    exact fun e => disjoint_left.mp st hs (e.symm ▸ mem_univ _)
  have h := l.step_bound k.toLeast ns se (Subset.rfl : S ⊆ S) (B := B) (by
    intro i hi j ij
    rcases cover j with t|t|t
    · exact .inl t
    · exact (cut i hi j t ij).elim
    exact .inr t)
  have g := l.reverse.step_bound k.reverse.toLeast nt te (Subset.rfl : T ⊆ T) (B := B) (by
    intro j hj i ij
    rcases cover i with t|t|t
    · exact (cut i t j hj ij).elim
    · exact .inl t
    exact .inr t)
  have := l.load ds dt st
  omega

/-- Disjoint forward and backward waves have a quantitative cost. -/
theorem Levels.two_waves (l : Levels r p q a) (k : Packed r) (n : ℕ)
    (ns : S.Nonempty) (nt : T.Nonempty) (ds : Disjoint S B) (dt : Disjoint T B)
    (sep : Disjoint (wave r B S n) (wave (rev r) B T n)) :
    3^n * ((∑ i, p i) + 2*a - dist p q - toll p q B) ≤
      2^n * (deficit p a B S + deficit q a B T) := by
  have se : wave r B S n ≠ univ := by
    obtain ⟨t,ht⟩ := nt.mono (wave_start (rev r) B T n)
    exact fun e => disjoint_left.mp sep (e.symm ▸ mem_univ _) ht
  have te : wave (rev r) B T n ≠ univ := by
    obtain ⟨s,hs⟩ := ns.mono (wave_start r B S n)
    exact fun e => disjoint_left.mp sep hs (e.symm ▸ mem_univ _)
  have bound := l.load (wave_avoids r ds n) (wave_avoids (rev r) dt n) sep
  have h := add_le_add (l.wave_bound k.toLeast ns n se)
    (l.reverse.wave_bound k.reverse.toLeast nt n te)
  rw [← mul_add,← mul_add] at h
  exact le_trans (mul_le_mul_of_nonneg_left (by omega) (by positivity)) h

end
end Triangle.Strict
