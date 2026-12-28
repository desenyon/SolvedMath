module
public import N.Cycle

@[expose] public section
namespace Block
open Set
variable {n : ℕ}

theorem uncovered (r : ℕ) (hn : n = 2^(r+14)) :
    ∃ a : Rows n × Rows n, ∀ f : E n ≃ Fin (2*n),
      ∃ C, (mat a).IsCircuit C ∧ clear f C := by
  let t := 2^(r+8)
  let k := 16*t
  have h : n = 4*k := by
    rw [hn,show r+14 = r+8+6 by omega,pow_add]
    dsimp [k,t]
    ring
  have lack : ¬∀ a, ∃ e, Pass (stripe h) e a := by
    intro u
    exact (Nat.not_le.mpr (small (r := r) (t := t) rfl rfl h))
      (counting _ (by rw [hn]; positivity) u)
  push Not at lack
  obtain ⟨a,bad⟩ := lack
  refine ⟨a,fun f => ?_⟩
  by_contra! miss
  have g (I : Set (E n)) (s : clear f I) : (mat a).Indep I := by
    apply (Matroid.indep_iff_forall_subset_not_isCircuit
      (M := mat a) (show I ⊆ (mat a).E from subset_univ _)).mpr
    intro C t u
    exact miss C u (fun x hx y hy => s x (t hx) y (t hy))
  exact bad (arrange f) ⟨g _ (even_clear f),fun p => g _ (trials_clear h f p)⟩
