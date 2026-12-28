module
public import E.Recurrence

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter Topology
open scoped Classical
variable {R : Type} [CommRing R] [Fintype R] {k : ℕ} {M : Mix}

theorem descend (hk : 0 < k)
    {b a : ℝ} (hb : 0 ≤ b) (ha : b < a) (h : ∀ᶠ m in atTop, Bound M R (k+1) m b) :
    ∀ᶠ m in atTop, Bound M R k m a := by
  let d := (a-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr ha)
  let e := (1-M.c)*d/4
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr M.c_lt) hd) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt ((M.c+2*M.bound e)/e)
  have w : ∀ᶠ m : ℕ in atTop, (M.c+2*M.bound e)/(m+1:ℝ) ≤ e := by
    filter_upwards [eventually_ge_atTop r] with m hm
    have g := (div_lt_iff₀ he).mp hr
    have u : (r:ℝ) ≤ (m:ℝ) + 1 := by
      have z : (r:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (g.le.trans
      ((mul_le_mul_of_nonneg_right u he.le).trans_eq (mul_comm _ _)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and w)
  have t (j : ℕ) : Bound M R k (N+j) (b+d+M.c^j) := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact Bound.mono (simple M R k _) (by linarith)
    | succ j ih =>
      obtain ⟨u,v⟩ := hN (N+j) (by omega)
      refine Bound.mono (recurrence (m:=N+j) hk (by linarith [pow_nonneg M.c_nn j]) ih u he) ?_
      rw [pow_succ]
      unfold e at v ⊢
      linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one M.c_nn M.c_lt).eventually (gt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop (N+J)] with m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ m by omega)
  have g : M.c^j < d := hJ j (by omega)
  exact Bound.mono (b:=a) (t j) (by unfold d at *;linarith)

theorem high_slack (M : Mix) (R : Type) [CommRing R] [Fintype R] {a : ℝ} (ha : 0 < a) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m, Bound M R k m a := by
  obtain ⟨K,h⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/4 by norm_num) M.rho_lt
  have t : Tendsto (tail K) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => (2:ℝ)^K * (1/2)^k) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul ((2:ℝ)^K)
  obtain ⟨u,w⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds ha))
  exact ⟨u,fun k hk m => (tail_bound M R h.le k m).mono (w k hk).le⟩

theorem fixed_slack (M : Mix) (R : Type) [CommRing R] [Fintype R] (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) : ∀ᶠ m in atTop, Bound M R k m a := by
  obtain ⟨K,u⟩ := high_slack M R (half_pos ha)
  rcases le_total K k with h|h
  · exact Eventually.of_forall fun m => (u k h m).mono (half_le_self ha.le)
  suffices ∀ b : ℝ, a/2 < b → ∀ᶠ m in atTop, Bound M R k m b from this _ (half_lt_self ha)
  induction h using Nat.decreasingInduction with
  | self => exact fun _ hb => Eventually.of_forall fun m => (u K le_rfl m).mono hb.le
  | of_succ k _ ih =>
    intro b hb
    obtain ⟨c,hc,t⟩ := exists_between hb
    exact descend hk ((half_pos ha).trans hc).le t (ih (by omega) _ hc)

theorem decay (M : Mix) (R : Type) [CommRing R] [Fintype R] {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ k m, 0 < k → N ≤ k+m → Bound M R k m a := by
  obtain ⟨K,h⟩ := high_slack M R ha
  have u : ∀ᶠ m : ℕ in atTop, ∀ j : Fin K, Bound M R (j.val+1) m a :=
    eventually_all.mpr (fun j => fixed_slack M R (Nat.succ_pos _) ha)
  obtain ⟨L,t⟩ := eventually_atTop.mp u
  refine ⟨K+L,fun k m hk hm => ?_⟩
  by_cases g : K ≤ k
  · exact h _ g _
  cases k with
  | zero => omega
  | succ j => exact t m (by omega) ⟨j,by omega⟩
