module
public import Mixture

@[expose] public section
noncomputable section
namespace Independent
open Finset Real Filter
open scoped Classical Topology

theorem critical_window (q : ℕ) [Fact q.Prime] (odd : 2 < q)
    (p : ℕ → ℝ) (h : ∀ n, 0 ≤ p n) (u : ∀ n, p n ≤ 1)
    (c : ℝ) (window : Tendsto (fun n : ℕ => n*p n - log n) atTop (𝓝 c))
    (z : ℕ → ZMod q) :
    Tendsto (fun n : ℕ =>
      (∑ G : Fin n → Fin n → Bool,
        (∏ i, ∏ j, if G i j then p n else 1-p n) *
          (if ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
            ∀ i, G (σ i) i = true)).card : ZMod q) = z n then (1:ℝ) else 0)) -
      ((1-exp (-2*exp (-c)))*(if z n = 0 then 1 else 0)+exp (-2*exp (-c))/q))
      atTop (𝓝 0) := by
  apply (Expo.Poisson.critical q odd (p:=p) (c:=c) ⟨h,u,window⟩ z).congr'
  filter_upwards with n
  unfold Expo.Poisson.mixLaw Expo.Poisson.noHole Expo.size
  rw [ZMod.card]
  congr 1
  apply sum_congr rfl
  intro G _
  unfold Expo.weight Expo.ind Expo.matchCount
  split <;> simp_all only
  simp [Expo.ind]
