module
public import E.Spikes

@[expose] public section
noncomputable section
namespace Expo
open Real Filter
open scoped Classical Topology
variable (q : ℕ) [Fact q.Prime]

theorem lower (odd : 2 < q) (α : ℕ → ℝ) (unif : Universal q α) :
    Tendsto (fun n : ℕ => n*α n - log n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let g := max b 1
  have gp : 1 ≤ g := le_max_right _ _
  have large : b ≤ g := le_max_left _ _
  let t := exp (-(exp (-g-1)/2))
  have t1 : t < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have qp : 2 < (q:ℝ) := by exact_mod_cast odd
  have u : 0 < 1-1/(q:ℝ) := by
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (q:ℝ))]
    linarith
  have z := unif _ (mul_pos u (sub_pos.mpr t1))
  filter_upwards [z,tendsto_natCast_atTop_atTop.eventually (fixed_small g gp),
    eventually_gt_atTop 1] with n hn h s
  by_contra! low
  obtain ⟨n,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  let x : ℝ := (n+1:ℕ)
  let p := (log x+g)/x
  have xp : 0 < x := by unfold x; positivity
  have a : α (n+1) ≤ p := by
    rw [show p = (log x+g)/x by rfl,le_div_iff₀ xp]
    change x * α (n+1) - log x < b at low
    linarith only [low,large]
  obtain ⟨p0,p1,p2⟩ := h
  have o : p ≤ 1 := p1.trans (by norm_num)
  have y := hn (spike (ZMod q) n p0 o) (spike_atom (ZMod q) n p0 o p1 a) 0
  have m := spike_bias (ZMod q) n p0 o
  rw [show size (ZMod q) = (q:ℝ) by simp [size,ZMod.card]] at m
  have e : x*p = log x+g := mul_div_cancel₀ _ xp.ne'
  have w : 2*x*p^2 ≤ 1 := p2
  have v : ((n:ℝ)+1)*p = log (n+1:ℝ)+g := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact e
  have j : 2*((n:ℝ)+1)*p^2 ≤ 1 := by rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_one];exact w
  have l := fixed_slack (by omega : 1 ≤ n) p1 v j
  exact (not_le.mpr (abs_lt.mp y).2) ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left l 1) u.le).trans m)
