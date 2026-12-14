import Stars.Deletion
import Stars.Identity
import Stars.Spin

/-! Sharp universal bound. No analytic or graph-theoretic estimates are assumed. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

theorem bound_subset (s : Finset E) :
    G.mass s ^ 6 ≤ (102:ℝ)^Fintype.card V := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ i, (G.inc s i).card ≤ 3
    · rw [mass, G.identity s h]
      exact G.spin_bound s h
    push_neg at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.inc s v).card by omega)
    exact (pow_le_pow_left₀ (G.mass_nn s) (G.deletion s v hv e he) 6).trans
      (ih (s.erase e) (erase_ssubset (mem_filter.mp he).1))

/-- N(G)^6 ≤ 102^|V|, with N(G) the actual number of valid edge colorings. -/
theorem sharp_upper : G.count ^ 6 ≤ 102 ^ Fintype.card V := by
  have h := G.bound_subset univ
  rw [G.mass_univ] at h
  exact_mod_cast h
end Stars.Host
