module
public import E.Recurrence

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter Topology
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {k : ℕ} {M : Mix F}

theorem descend (odd : (2:F) ≠ 0) (hk : 0 < k)
    {b a : ℝ} (hb : 0 ≤ b) (ha : b < a) (h : ∀ᶠ m in atTop, Bound M (k+1) m b) :
    ∀ᶠ m in atTop, Bound M k m a := by
  let d := (a-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr ha)
  let e := (1-M.c)*d/4
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr M.c_lt) hd) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt ((M.c+2*M.bound e)/e)
  have w : ∀ᶠ m : ℕ in atTop, (M.c+2*M.bound e)/(m+1+(k:ℝ)) ≤ e := by
    filter_upwards [eventually_ge_atTop r] with m hm
    have g := (div_lt_iff₀ he).mp hr
    have u : (r:ℝ) ≤ (m:ℝ) + 1 + k := by
      have z : (r:ℝ) ≤ m := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact (div_le_iff₀ (by positivity)).mpr (g.le.trans
      ((mul_le_mul_of_nonneg_right u he.le).trans_eq (mul_comm _ _)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and w)
  have t (j : ℕ) : Bound M k (N+j) (b+d+M.c^j) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact Bound.mono (triv_bound M k _) (by linarith)
    | succ j ih =>
      obtain ⟨u,v⟩ := hN (N+j) (by omega)
      refine Bound.mono (recurrence odd hk (by linarith [pow_nonneg M.c_nn j]) ih u he) ?_
      rw [pow_succ]
      unfold e at v ⊢
      linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one M.c_nn M.c_lt).eventually (gt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop (N+J)] with m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ m by omega)
  have g : M.c^j < d := hJ j (by omega)
  exact fun {_} => Bound.mono (b:=a) (t j) (by unfold d at *;linarith)

theorem propagate (M : Mix F) (odd : (2:F) ≠ 0) {k K : ℕ} (hk : 0 < k) (h : k ≤ K)
    {a : ℝ} (ha : M.rho^(K+1) / (1-M.rho) < a) :
    ∀ᶠ m in atTop, Bound M k m a := by
  induction h using Nat.decreasingInduction generalizing a with
  | self => exact Eventually.of_forall fun m => Bound.mono (tail_bound M K m) ha.le
  | of_succ k _ ih =>
    obtain ⟨b,u,v⟩ := exists_between ha
    have hb : 0 ≤ b := le_trans (div_nonneg (pow_nonneg M.rho_nn _)
      (sub_nonneg.mpr M.rho_lt.le)) u.le
    exact descend odd hk hb v (ih (by omega) u)

theorem decay (M : Mix F) (odd : (2:F) ≠ 0) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m in atTop, Bound M k m a := by
  have h := sub_pos.mpr M.rho_lt
  obtain ⟨K,u,v⟩ := ((eventually_ge_atTop k).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one M.rho_nn M.rho_lt).eventually
      (gt_mem_nhds (mul_pos ha h)))).exists
  exact propagate M odd hk u ((div_lt_iff₀ h).mpr
    (lt_of_le_of_lt (pow_le_pow_of_le_one M.rho_nn M.rho_lt.le (Nat.le_succ K)) v))
