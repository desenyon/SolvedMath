module
public import E.Fiber

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]
    {W : AddSubgroup R} {M : Mix} {r s m k : ℕ} {x : V} {U : Finset V}

theorem tail_rec (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    (hx : x ∉ U) (hu : U.card = s+(r+1)+k) :
    pr (joint p) (Bad r (s+(r+2)) W (insert x U)) ≤
      M.rho^(k+1) * pr (joint p) (Bad r (s+(r+2)) W U) + pr (joint p) (Bad r s W U) := by
  unfold pr
  rw [block_sample p (fun E => x ∈ E),← avg_mul,← avg_add]
  apply avg_le
  intro A
  change pr (joint p) (fun X => Bad r (s+(r+2)) W (insert x U) (expose x A X)) ≤ _
  by_cases h : Bad r s W U A
  · rw [yes h]
    exact (pr_le _ _).trans (le_add_of_nonneg_left (mul_nonneg (pow_nonneg M.rho_nn _) (ind_nonneg _)))
  rw [no h,add_zero]
  by_cases w : Bad r (s+(r+2)) W U A
  · rw [yes w,mul_one]
    exact tail_step M p hp A hx hu h
  have g (X) : ¬Bad r (s+(r+2)) W (insert x U) (expose x A X) :=
    fun t => w (bad_old W A X hx t)
  simp [pr,g,w]

def Decays (r : ℕ) (W : AddSubgroup R) :=
  1 ∉ W ∧ (r=0 → ∀ z : R ⧸ W, z+z = 0 → z=0)

def Bound (M : Mix) (R : Type) [CommRing R] [Fintype R] (k m : ℕ) (a : ℝ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (W : AddSubgroup R), Decays r W →
    ∀ U : Finset V, U.card = m*(r+2)+k →
      ∀ p : Weights V (Dist R), (∀ E, Allowed M (p E)) → pr (joint p) (Bad r (m*(r+2)) W U) ≤ a

theorem Bound.mono {a b : ℝ} (h : Bound M R k m a) (e : a ≤ b) : Bound M R k m b :=
  fun V _ _ r W d U hu p hp => (h V r W d U hu p hp).trans e

theorem simple (M : Mix) (R : Type) [CommRing R] [Fintype R] (k m : ℕ) : Bound M R k m 1 :=
  fun _ _ _ _ _ _ _ _ _ _ => pr_le _ _

def tail (K k : ℕ) : ℝ := 2^K * (1/2:ℝ)^k

theorem tail_le {K k : ℕ} (h : k ≤ K) : 1 ≤ tail K k := by
  unfold tail
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

theorem tail_calc {K k r : ℕ} (h : M.rho^K ≤ 1/4) (g : K ≤ k+2) :
    M.rho^(k+2) * tail K k + tail K (k+1+(r+1)) ≤ tail K (k+1) := by
  have a := (pow_le_pow_of_le_one M.rho_nn M.rho_lt.le g).trans h
  have b : tail K (k+1+(r+1)) ≤ tail K (k+2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (by positivity)
  have c := mul_le_mul_of_nonneg_right a (show 0 ≤ tail K k by unfold tail;positivity)
  unfold tail at b c ⊢
  rw [pow_succ (1/2:ℝ) k]
  rw [pow_succ _ (k+1),pow_succ] at b
  linarith

theorem tail_bound (M : Mix) (R : Type) [CommRing R] [Fintype R] {K : ℕ}
    (h : M.rho^K ≤ 1/4) (k m : ℕ) : Bound M R k m (tail K k) := by
  induction m generalizing k with
  | zero =>
    intro V _ _ r W d U hu p _
    have w (A : Weights V R) : ¬Bad r (0*(r+2)) W U A := by
      intro b
      have a := b ∅ (empty_subset _) (by simp)
      rw [pm_empty] at a
      exact d.1 a
    simp only [pr,no (w _),avg_const]
    unfold tail;positivity
  | succ m ih =>
    induction k with
    | zero => exact (simple M R 0 _).mono (tail_le (Nat.zero_le K))
    | succ k hk =>
      by_cases g : k+1 ≤ K
      · exact (simple M R (k+1) _).mono (tail_le g)
      intro V _ _ r W d U hu p hp
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
      let T := U.erase x
      have c : T.card = m*(r+2) + (r+1) + (k+1) := by
        unfold T
        rw [card_erase_of_mem hx,hu,Nat.succ_mul]
        omega
      have a := hk V r W d T (by rw [Nat.succ_mul];omega) p hp
      have b := ih (k+1+(r+1)) V r W d T (by omega) p hp
      rw [Nat.succ_mul] at a ⊢
      have w := tail_rec (W:=W) p hp (notMem_erase x U) c
      rw [insert_erase hx] at w
      exact w.trans ((add_le_add (mul_le_mul_of_nonneg_left a (pow_nonneg M.rho_nn _)) b).trans
        (tail_calc h (by omega)))
