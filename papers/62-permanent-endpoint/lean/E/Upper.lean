module
public import E.Choice

@[expose] public section
noncomputable section
namespace Expo
open Real Filter Data Finset
open scoped Classical Topology
variable (q : ℕ) [Fact q.Prime]

def Universal (α : ℕ → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ L : Laws (ZMod q) n n,
      (∀ j i, CeilLaw (α n) (L j i)) →
      ∀ z, |pr (entries L) (fun X => pm X = z) - 1/q| < δ

theorem upper (odd : 2 < q) (α : ℕ → ℝ)
    (slack : Tendsto (fun n : ℕ => n*α n - log n) atTop atTop) :
    Universal q α := by
  intro δ d
  obtain ⟨c,cp,cu,g⟩ := arc_exists q
  obtain ⟨P,e,b⟩ := choose_params cp cu d
  subst c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (limits P b),
    slack.eventually (eventually_ge_atTop (P.g+1)),eventually_gt_atTop 0] with n h t p
  obtain ⟨r,y,lo⟩ := h
  have a : 0 < (n:ℝ) := by exact_mod_cast p
  have x : (model P n).temp ≤ α n := by rw [y,div_le_iff₀ a];linarith only [t]
  intro L hp z
  have u := result r (prime_odd q odd) g rfl (L:=L)
    (fun i j w => (hp i j w).trans (by linarith only [x])) z
  rw [show size (ZMod q) = (q:ℝ) by simp [size,ZMod.card]] at u
  exact u.trans_lt lo
