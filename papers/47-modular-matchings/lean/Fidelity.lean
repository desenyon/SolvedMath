module
public import Matchings

public section
namespace Independent
open Finset
open scoped Classical

theorem matchings (q : ℕ) (hq : 2 ≤ q) (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/2)
    (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n d k : ℕ, N ≤ n → 2 ≤ d → 2 ≤ k → n = k*d → (d = 2 → Odd q) →
      let S := (univ : Finset (Fin n)).powersetCard d
      ∀ p : ↥S → ℝ, (∀ E, t ≤ p E ∧ p E ≤ 1-t) → ∀ z : ZMod q,
        let count (H : ↥S → Bool) := (univ.filter (fun P : Finset (Finset (Fin n)) =>
          (∀ E ∈ P, ∃ h : E ∈ S, H ⟨E,h⟩ = true) ∧ (∀ x, ∃! E, E ∈ P ∧ x ∈ E))).card
        |(∑ H : ↥S → Bool with (count H : ZMod q) = z, ∏ E, if H E then p E else 1-p E)
          - 1 / (q : ℝ)| < a := by
  obtain ⟨N,h⟩ := Expo.mod_match q hq t ht hs a ha
  refine ⟨N,fun n d k hn hd hk e o p hp z => ?_⟩
  dsimp only
  rw [sum_filter]
  have v := h n d k hn hd hk e o p hp z
  simp only [Expo.ind,mul_ite,mul_one,mul_zero] at v
  simpa only [Expo.number,Expo.edges] using v
