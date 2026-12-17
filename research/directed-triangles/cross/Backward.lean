import CutWeight

/-! Reverse growth using the forward weights. This is distinct from
applying the forward growth bound to the transpose with swapped weights. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q : V → ℤ} {a : ℤ} {S T B : Finset V}

def surplus (p : V → ℤ) (a : ℤ) (B S : Finset V) := weight p S + a - 2*weight p B

theorem complement_deficit (p : V → ℤ) (a : ℤ) (h : Disjoint S B) :
    deficit p a B (univ \ (S ∪ B)) = surplus p a B S := by
  have t := weight_diff p (subset_univ (S ∪ B))
  unfold deficit surplus weight at *
  rw [sum_union h] at t
  omega

theorem Levels.back_step (l : Levels r p q a) (k : Least r)
    (ns : S.Nonempty) (free : Disjoint T B) (ne : T ∪ B ≠ univ)
    (inc : S ⊆ T) (back : ∀ i, ∀ j ∈ S, r i j → i ∈ T ∨ i ∈ B) :
    3 * surplus p a B S ≤ 2 * surplus p a B T := by
  let X := univ \ (T ∪ B)
  let Y := univ \ (S ∪ B)
  have nx : X.Nonempty := by
    obtain ⟨i,hu,hi⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ne⟩)
    exact ⟨i,mem_sdiff.mpr ⟨hu,hi⟩⟩
  have xy : X ⊆ Y := sdiff_subset_sdiff (Subset.rfl) (union_subset_union inc Subset.rfl)
  have small : X ≠ univ := by
    obtain ⟨i,hi⟩ := ns
    exact fun e => (mem_sdiff.mp (show i ∈ X by rw [e];simp)).2 (mem_union.mpr (.inl (inc hi)))
  have edges (i) (hi : i ∈ X) (j) (ij : r i j) : j ∈ Y ∨ j ∈ B := by
    by_cases bj : j ∈ B
    · exact .inr bj
    have nj : j ∉ S := fun sj => (mem_sdiff.mp hi).2 (mem_union.mpr (back i j sj ij))
    exact .inl (mem_sdiff.mpr ⟨mem_univ _,fun g => (mem_union.mp g).elim nj bj⟩)
  have h := l.step_bound k nx small xy edges
  rwa [complement_deficit p a (Disjoint.mono_left inc free),complement_deficit p a free] at h

theorem Levels.back_wave (l : Levels r p q a) (k : Least r)
    (ns : S.Nonempty) (free : Disjoint S B) (n : ℕ)
    (ne : wave (rev r) B S n ∪ B ≠ univ) :
    3^n * surplus p a B S ≤ 2^n * surplus p a B (wave (rev r) B S n) := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    have inc := wave_step (rev r) B S n
    have old : wave (rev r) B S n ∪ B ≠ univ := by
      intro h
      exact ne (univ_subset_iff.mp (h ▸ union_subset_union inc (Subset.rfl : B ⊆ B)))
    have step := l.back_step k (ns.mono (wave_start (rev r) B S n))
      (wave_avoids (rev r) free (n+1)) ne inc (by
        intro i j hj ij
        by_cases bi : i ∈ B
        · exact .inr bi
        left
        rw [wave]
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,bi,j,hj,ij⟩)))
    have h := mul_le_mul_of_nonneg_left (ih old) (by decide : (0:ℤ) ≤ 3)
    have t := mul_le_mul_of_nonneg_left step (show (0:ℤ) ≤ 2^n from by positivity)
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,mul_left_comm ((3:ℤ)^n)]
    rw [mul_left_comm 3 ((2:ℤ)^n)] at h
    exact h.trans t

end
end Triangle.Strict
