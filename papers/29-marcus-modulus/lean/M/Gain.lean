module
public import M.Discount

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

def gain (y : I → ℝ) (τ σ : Perm I) (i : I) (d : I → ℝ) :=
  (6/7)*(∑ j, available y τ σ i j * d j)/stock y τ σ i - 2*d (σ i)

theorem gain_sum {J : Type} [Fintype J] (y : I → ℝ) (τ σ : Perm I) (i : I) (d : J → I → ℝ) :
    gain y τ σ i (fun j => ∑ b, d b j) = ∑ b, gain y τ σ i (d b) := by
  simp only [gain,mul_sum]
  simp only [sum_sub_distrib,sum_div]
  congr 1
  rw [sum_comm]

variable {τ : Perm I}

theorem Bet.guarantee (B : Bet τ) {P : I → I → ℝ} (hn : ∀ i j, 0 ≤ P i j)
    {σ : Perm I} {i : I} (hp : 0 < P i (σ i)) :
    log (P i (σ i)) - log (stock (P i) τ σ i) + gain (P i) τ σ i (B.d σ i)
      ≤ log ((B.forecast P hn).prob σ i (σ i)) := by
  obtain ⟨hs,ht⟩ := B.stake_pos P hn σ i hp
  have hj := stock_pos (hn i) τ σ i hp
  have hm : ∑ j, B.stake P σ i j =
      stock (P i) τ σ i - (6/7)*∑ j, available (P i) τ σ i j * B.d σ i j := by
    rw [stock,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold stake adj
    ring
  have hh := log_le_sub_one_of_pos (div_pos ht hj)
  rw [log_div ht.ne' hj.ne'] at hh
  conv_rhs at hh =>
    rw [hm,sub_div,div_self hj.ne']
  change _ ≤ log (B.stake P σ i (σ i) / ∑ j, B.stake P σ i j)
  rw [log_div hs.ne' ht.ne']
  have hs' : log (B.stake P σ i (σ i)) = log (P i (σ i)) + log (adj (B.d σ i (σ i))) := by
    rw [stake,actual,log_mul hp.ne' (adj_pos (B.binary σ i _)).ne']
  rw [hs',gain]
  linarith [adj_log (B.binary σ i (σ i))]

theorem Bet.cost (B : Bet τ) {P : I → I → ℝ} (hn : ∀ i j, 0 ≤ P i j)
    {w : Perm I → ℝ} (hw : ∀ σ, 0 ≤ w σ) (ht : ∑ σ, w σ = 1)
    (hp : ∀ σ, 0 < w σ → ∀ i, 0 < P i (σ i)) :
    ∑ σ, w σ * ((∑ i, (log (P i (σ i)) - log (stock (P i) τ σ i) +
      gain (P i) τ σ i (B.d σ i))) - log (w σ)) ≤ 0 := by
  have hf (σ : Perm I) (hx : 0 < w σ) (i : I) :
      0 < (B.forecast P hn).prob σ i (σ i) := by
    obtain ⟨ha,hb⟩ := B.stake_pos P hn σ i (hp σ hx i)
    exact div_pos ha hb
  apply le_trans _ ((B.forecast P hn).log_bound hw ht hf)
  apply sum_le_sum
  intro σ _
  rcases (hw σ).eq_or_lt with e|h
  · rw [←e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_iff_right _ |>.mpr
    (sum_le_sum fun i _ => B.guarantee hn (hp σ h i))) h.le

end Modulus
