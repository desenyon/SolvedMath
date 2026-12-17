import Frontier

/-! Quantitative expansion in the complement of an arbitrary set.
The bound uses the proper-set inequality at each step. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}
  {B S T : Finset V}

/-- Vertices reached in at most n steps, never entering B after the start. -/
def wave (r : V → V → Prop) (B S : Finset V) : ℕ → Finset V
  | 0 => S
  | n+1 => wave r B S n ∪ univ.filter
      (fun v => v ∉ B ∧ ∃ u ∈ wave r B S n, r u v)

theorem wave_step (r : V → V → Prop) (B S : Finset V) (n : ℕ) :
    wave r B S n ⊆ wave r B S (n+1) := by
  rw [wave]
  exact subset_union_left

theorem wave_start (r : V → V → Prop) (B S : Finset V) (n : ℕ) :
    S ⊆ wave r B S n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans (wave_step r B S n)

theorem wave_avoids (r : V → V → Prop) (free : Disjoint S B) (n : ℕ) :
    Disjoint (wave r B S n) B := by
  induction n with
  | zero => exact free
  | succ n ih =>
    rw [wave]
    refine disjoint_left.mpr ?_
    intro i hi h
    rcases mem_union.mp hi with e|e
    · exact disjoint_left.mp ih e h
    exact (mem_filter.mp e).2.1 h

def deficit (p : V → ℤ) (a : ℤ) (B S : Finset V) :=
  (∑ i, p i) + a - 3*weight p B - weight p S

theorem Levels.step_bound (l : Levels r p q a) (k : Least r)
    (ns : S.Nonempty) (ne : S ≠ univ) (inc : S ⊆ T)
    (out : ∀ i ∈ S, ∀ j, r i j → j ∈ T ∨ j ∈ B) :
    3 * deficit p a B T ≤ 2 * deficit p a B S := by
  have hp (i) := (l.left i).le
  obtain ⟨v,_,h⟩ := k.boundary ns ne hp (B := (T \ S) ∪ B) (by
    intro i hi j ij
    by_cases hj : j ∈ S
    · exact .inl hj
    exact .inr (mem_union.mpr ((out i hi j ij).imp_left fun t => mem_sdiff.mpr ⟨t,hj⟩)))
  rw [l.out] at h
  have d := weight_diff p inc
  have u := weight_union hp (T \ S) B
  unfold deficit weight at *
  omega

theorem Levels.wave_bound (l : Levels r p q a) (k : Least r) (ns : S.Nonempty)
    (n : ℕ) (ne : wave r B S n ≠ univ) :
    3^n * deficit p a B (wave r B S n) ≤ 2^n * deficit p a B S := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    have inc := wave_step r B S n
    have old : wave r B S n ≠ univ := fun e => ne (univ_subset_iff.mp (e ▸ inc))
    have h := l.step_bound k (ns.mono (wave_start r B S n)) old inc (B := B) (by
      intro i hi j ij
      by_cases bj : j ∈ B
      · exact .inr bj
      left
      rw [wave]
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,bj,i,hi,ij⟩)))
    have g := mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 3^n from by positivity)
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,mul_left_comm ((2:ℤ)^n)]
    exact g.trans ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (ih old) (by decide)))

end
end Triangle.Strict
