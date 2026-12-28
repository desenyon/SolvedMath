module
public import E.Scale

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {q r c δ M : ℝ} {K d L : ℕ}

structure Bounds (q c δ r M : ℝ) (K L : ℕ) : Prop where
  hq : 3≤q
  hc : 0<c
  cu : c<1
  hd : 0<δ
  hr : 0<r
  ru : r≤1
  hm : 0<M
  hk : 3≤K
  hl : 3≤L
  tight : (2*q+1)*r ≤ c/2
  middle : q*r ≤ 1/18
  large : ∀ d : ℕ, K≤d → cutoff q δ d + bulk q * cap q d ≤ r^2/20
  wide : ∀ m : ℕ, L<m → bulk q ≤ (m:ℝ)*r^2/20
  seed : q^L ≤ M*r^K
  pay : 4*q/c ≤ M*r^K
  pay2 : 40*q^2 ≤ M*r^K

theorem cutoff_limit (h : 3≤q) (δ : ℝ) :
    Tendsto (fun d => cutoff q δ d + bulk q * cap q d) atTop (nhds 0) := by
  have p : 1 < q := by linarith
  have a := tendsto_pow_const_div_const_pow_of_one_lt 0 p
  have b := tendsto_pow_const_div_const_pow_of_one_lt 1 p
  have v : Tendsto (fun d => cap q d) atTop (nhds 0) := by
    simpa only [cap,pow_zero,pow_one,zero_mul,zero_add,add_div,mul_div_right_comm]
      using a.add (b.mul_const (q-1))
  have t := (((a.comp (tendsto_sub_atTop_nat 2)).const_mul 2).const_mul (q^3*(1/δ))).add
      (v.const_mul (bulk q))
  simpa only [cutoff,Function.comp_def,pow_zero,mul_zero,zero_add,← mul_div_assoc,mul_one] using t

theorem make_bounds (h : 3≤q) (a : 0<c) (u : c<1) (s : 0<δ) (N : ℕ) :
    ∃ r M : ℝ, ∃ K L : ℕ, N≤L ∧ Bounds q c δ r M K L := by
  have p : 0<q := by linarith
  let r := min (min (1:ℝ) (c/2/(2*q+1))) (1/18/q)
  have hr : 0<r := by unfold r; positivity
  have hw := (cutoff_limit h δ).eventually_lt_const (show (0:ℝ)<r^2/20 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hw.and (eventually_ge_atTop 3))
  have hb := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (20*bulk q/r^2))
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((hb.and (eventually_ge_atTop 3)).and (eventually_ge_atTop N))
  let D := q^L + 4*q/c + 40*q^2
  have hm : 0<D := by unfold D;positivity
  refine ⟨r,D/r^K,K,L,(hL _ le_rfl).2,h,a,u,s,hr,?_,by positivity,
    (hK _ le_rfl).2,(hL _ le_rfl).1.2,?_,?_,fun d hd => (hK d hd).1.le,?_,?_,?_,?_⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ p).mp (min_le_right _ _)
  · intro m l
    have b := (div_le_iff₀ (by positivity : 0<r^2)).mp (hL m l.le).1.1
    linarith
  all_goals rw [div_mul_cancel₀ _ (by positivity : r^K ≠ 0)]
  all_goals unfold D; linarith [show 0<q^L by positivity,show 0<4*q/c by positivity,sq_nonneg q]

def wall (r M : ℝ) (K m d : ℕ) := M*r^(min K d)*(m:ℝ)

namespace Bounds
variable (g : Bounds q c δ r M K L)
include g

theorem wall_nonneg (m d : ℕ) : 0 ≤ wall r M K m d :=
  mul_nonneg (mul_nonneg g.hm.le (pow_nonneg g.hr.le _)) (Nat.cast_nonneg _)

theorem wall_base (m d : ℕ) (b : m≤L) : (m:ℝ)*q^m ≤ wall r M K m d := by
  unfold wall
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ (show 1≤q by linarith [g.hq]) b).trans
    g.seed).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.hr.le g.ru
      (min_le_left _ _)) g.hm.le)) (Nat.cast_nonneg _)

theorem wall_mon {m m' d d' : ℕ} (a : m≤m') (b : d'≤d) :
    wall r M K m d ≤ wall r M K m' d' :=
  mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.hr.le g.ru
    (min_le_min_left K b)) g.hm.le) (by exact_mod_cast a) (Nat.cast_nonneg _)
    (mul_nonneg g.hm.le (pow_nonneg g.hr.le _))

omit g in
theorem wall_fall (m d : ℕ) (b : d<K) :
    wall r M K m (d+1) = r*wall r M K m d := by
  simp only [wall,min_eq_right b.le,min_eq_right (Nat.succ_le_of_lt b),pow_succ]
  ring

theorem wall_back (m d : ℕ) (j : ℕ) (b : d≤j+2) :
    r^2*wall r M K m j ≤ wall r M K m d := by
  unfold wall
  rw [← mul_assoc,mul_left_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one g.hr.le g.ru (by omega)) g.hm.le) (Nat.cast_nonneg _)
