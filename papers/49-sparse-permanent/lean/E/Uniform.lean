module
public import E.Potential

@[expose] public section
noncomputable section
namespace Expo
open Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {k n m : ℕ} (M : Mix F)
    {N : ℝ}

theorem tail_cost (k m : ℕ) (u : 1 < N) (b : log N ≤ M.t*k)
    (a : 128*(1+log N) ≤ M.t * pot M.t N k) (y : 0 < n) (s : (n:ℝ) ≤ N) :
    RangeCost M k m (pot M.t N k/n) := by
  have r := log_pos u
  have p := M.pos
  have h : k ≠ 0 := by intro e; simp [e] at b; linarith
  simp only [RangeCost,h,↓reduceIte]
  apply Bound.mono (M:=M) (m:=m) (k:=k) (tail_bound M k m)
  have d : M.rho^(k+1) ≤ 1/N := by
    have e : M.rho ≤ exp (-M.t) := by unfold Mix.rho; linarith [add_one_le_exp (-M.t)]
    apply (pow_le_pow_left₀ M.rho_nn e (k+1)).trans
    rw [← Real.exp_nat_mul,one_div,← exp_log (show 0 < N by linarith),← exp_neg,exp_le_exp]
    push_cast
    linarith
  have c : 0 < (n:ℝ) := by positivity
  rw [show 1-M.rho = M.t by unfold Mix.rho; ring]
  apply (div_le_div_of_nonneg_right (d.trans (one_div_le_one_div_of_le c s)) p.le).trans
  field_simp
  linarith

theorem cost_step (odd : (2:F) ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    (h : RangeCost M k m a) (g : RangeCost M (k+1) m b) (e : m+1+k=n+2)
    (hl : 16 ≤ M.t*((n+2:ℕ):ℝ)) :
    RangeCost M k (m+1) (step M.t k ((n+2:ℕ):ℝ) a b) := by
  simp only [RangeCost,Nat.succ_ne_zero,↓reduceIte] at g
  by_cases ne : k=0
  · subst k
    obtain rfl : m=n+1 := by omega
    simp only [RangeCost,↓reduceIte] at h ⊢
    exact step_square ha h g hl
  simp only [RangeCost,ne,↓reduceIte] at h ⊢
  exact step_rect odd ha h g ne e hl

theorem RangeCost.mono {M : Mix F} {a b : ℝ} (h : RangeCost M k m a) (w : a ≤ b) :
    RangeCost M k m b := by
  by_cases ne : k = 0
  · simp only [RangeCost,ne,↓reduceIte] at h ⊢
    exact fun L g z => (h L g z).trans w
  simp only [RangeCost,ne,↓reduceIte] at h ⊢
  exact Bound.mono h w

theorem control (odd : (2:F) ≠ 0) (u : 1 < N) (hm : 0 < m)
    (e : m+k=n) (s : (n:ℝ) ≤ N) (d : M.t*k ≤ log N + 1) :
    RangeCost M k m (pot M.t N k/n) := by
  induction m generalizing k n with
  | zero => omega
  | succ m ih =>
    have y : 0 < n := by omega
    have f : (k:ℝ)+1 ≤ N := le_trans (by exact_mod_cast (show k+1 ≤ n by omega)) s
    have l := pot_floor M.pos u.le f d
    by_cases big : log N ≤ M.t*k
    · exact tail_cost M k (m+1) u big l y s
    have p := M.pos
    have w := log_pos u
    by_cases small : (n:ℝ) ≤ pot M.t N k
    · apply basic
      rw [le_div_iff₀ (by positivity),one_mul]
      exact small
    have q : 128*(1+log N) < M.t*n := l.trans_lt (mul_lt_mul_of_pos_left (lt_of_not_ge small) p)
    have r : 0 < m := by
      by_contra! t
      have eq : (n:ℝ) = k+1 := by exact_mod_cast (show n=k+1 by omega)
      rw [eq,mul_add,mul_one] at q
      linarith [M.small]
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    have h := ih (k:=k) (n:=j+1) r (by omega)
      (le_trans (by exact_mod_cast (show j+1 ≤ j+2 by omega)) s) d
    have g : RangeCost M (k+1) m (pot M.t N (k+1)/((j+2:ℕ):ℝ)) := ih (k:=k+1) (n:=j+2) r (by omega) s (by push_cast;linarith [M.small])
    have nn : 0 ≤ pot M.t N k := nonneg_of_mul_nonneg_right (by linarith) p
    refine (cost_step M odd (div_nonneg nn (by positivity)) h g e (by linarith)).mono ?_
    have b := pot_step M u.le (by push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) j)] :
      (2:ℝ) ≤ ((j+2:ℕ):ℝ)) s k l (le_of_not_ge small)
    rw [show ((j+2:ℕ):ℝ)-1 = ((j+1:ℕ):ℝ) by push_cast;ring] at b
    exact b

theorem uniformity (odd : (2:F) ≠ 0) (hn : 1 < n) :
    Bal M n (8192*(1 + log n)/(M.t*n)) := by
  have u : 1 < (n:ℝ) := by exact_mod_cast hn
  have h := control M odd u (by omega : 0 < n) (Nat.add_zero n) le_rfl
    (by rw [Nat.cast_zero,mul_zero]; linarith [log_pos u])
  simp only [RangeCost,↓reduceIte,pot,Nat.cast_zero,zero_add,Real.log_one,mul_zero,sub_zero] at h
  convert h using 1
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring
