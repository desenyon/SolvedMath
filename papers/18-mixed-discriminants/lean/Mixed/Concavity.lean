module
public import Mixed.Induction

@[expose] public section
noncomputable section
namespace Mixed
open Real Finset Matrix

theorem delta_step (k : ℕ) (hk : 1 ≤ k) : delta (k+1) ≤ delta k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hd := (div_le_iff₀ (by positivity)).mp (delta_lower k hk)
  have hs := (le_div_iff₀ hp).mp (log_ratio (show (0:ℝ)<k+1 by positivity) hp)
  have hm : log (k+1:ℝ) - log k ≤ 2 * delta k := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  have hg := g_delta k hk
  have he := g_step k
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
  rw [show delta (k+1) = g (k+1) - g k by simp [delta]]
  linarith

theorem delta_anti {k r : ℕ} (hk : 1 ≤ k) (hr : k ≤ r) : delta r ≤ delta k := by
  induction r,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (delta_step n (hk.trans hn)).trans ih

theorem g_tangent (r k : ℕ) (hr : 1 ≤ r) :
    g k ≤ g r + delta r * ((k:ℝ)-r) := by
  rcases le_total r k with h|h
  · induction k,h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h1 := delta_anti hr (show r ≤ n+1 by omega)
      rw [show delta (n+1) = g (n+1) - g n by simp [delta]] at h1
      push_cast
      linarith
  · have aux (n : ℕ) (hn : k ≤ n) (hn' : n ≤ r) :
        g k ≤ g n + delta r * ((k:ℝ)-n) := by
      induction n,hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have h1 := delta_anti (by omega) hn'
        rw [show delta (n+1) = g (n+1) - g n by simp [delta]] at h1
        push_cast
        linarith [ih (by omega)]
    exact aux r h le_rfl

theorem upper_fac (r : ℕ) (hr : 1 ≤ r) :
    (r:ℝ) * g r ≤ r * (log r - 1) + 1 + log r := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := (le_div_iff₀ (show (0:ℝ)<n+1 by positivity)).mp
      (log_ratio (show (0:ℝ)<n by exact_mod_cast hn) (show (0:ℝ)<n+1 by positivity))
    push_cast
    linarith [g_step n]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem value_le {a : I → ℝ} (ha : UnitRow a) (r : ℕ) (hr : 1 ≤ r)
    (hm : mean a univ ≤ r) : value a univ ≤ g r := by
  have h := avg_le ha univ (g_tangent r · hr)
  rw [avg_add,avg_const,avg_mul,avg_sub,avg_size,avg_const] at h
  have hp : 0 ≤ delta r := le_trans (by positivity) (delta_lower r hr)
  exact h.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hm)])

theorem trace_rep {U : Sq I} (hu : Orth U) (a : I → ℝ) :
    (rep U a).trace = mean a univ := by
  rw [rep,trace_mul_comm,← Matrix.mul_assoc,show Uᵀ * U = 1 from hu,one_mul,trace_diagonal]
  rfl

theorem trace_bound (A : I → Sq I) (hA : ∀ i, Contract (A i))
    (r : I → ℕ) (hr : ∀ i, 1 ≤ r i) (ht : ∀ i, (A i).trace ≤ r i) :
    0 ≤ disc A ∧ disc A ≤ exp (∑ i, g (r i)) := by
  choose U a hu ha he using fun i => spectral_unit (hA i)
  have hm (i) : mean (a i) univ ≤ r i := by rw [← trace_rep (hu i),← he]; exact ht _
  rw [show A = family U a from funext he]
  obtain ⟨hp,hq⟩ := bound_all I U a hu ha
  exact ⟨hp,hq.trans (exp_le_exp.mpr (Finset.sum_le_sum fun i _ => value_le (ha i) _ (hr i) (hm i)))⟩

end Mixed
