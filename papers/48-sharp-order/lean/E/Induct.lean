module
public import E.Params

@[expose] public section
noncomputable section
namespace Expo
open Filter Topology
variable {F : Type} [Field F] [Fintype F] {n m j K : ℕ} {L r t M : ℝ}

def band (F : Type) [Field F] [Fintype F] (K n : ℕ) (r M : ℝ) :=
  ∀ j ≤ K, ∀ m, m+j+1=n → beta F n m ≤ M*r^j

theorem bottom (odd : (2:F) ≠ 0) (hr : 0<r) (hl : 1/size F+3*r ≤ L)
    (hk : 1≤K) (hm : 0≤M) (h : band F K (m+2) r M)
    (he : ((m+3:ℕ):ℝ)^2 * size F^2 / size F^(m+3) ≤ r*M) :
    beta F (m+3) (m+2) ≤ M*L := by
  have a := h 0 (by omega) (m+1) rfl
  have b := h 1 hk m rfl
  rw [pow_zero,mul_one] at a
  rw [pow_one] at b
  have c := mul_le_mul_of_nonneg_left a (one_div_nonneg.mpr (size_pos F).le)
  linarith [start_rec odd m,mul_le_mul_of_nonneg_left hl hm,mul_nonneg hr.le hm]

theorem transfer (odd : (2:F) ≠ 0) (hr : 0<r) (hl : 1/size F+3*r ≤ L)
    (ht : 0<t) (hu : t<1) (hl' : L*t ≤ r)
    (last : 2 / size F ^ (K+1) + (1/t)*cap (size F) (K+2) ≤ r)
    (hm : 0≤M) (h : band F K n r M)
    (hj : 1≤j) (hk : j≤K) (e : m+(j+2)=n) (he : 1/((m:ℝ)+2) ≤ t*r^2) :
    beta F (n+1) (m+2) ≤ M*L*r^j := by
  have a := h j hk (m+1) (by omega)
  have b := h (j-1) (by omega) (m+2) (by omega)
  let Y := M*r^j
  have y : 0≤Y := by unfold Y; positivity
  have z : beta F n (m+2)/((m:ℝ)+2) ≤ t*r*Y := by
    rw [div_eq_mul_one_div]
    apply le_trans (mul_le_mul b he (by positivity) (by positivity))
    unfold Y
    rw [show r^j = r^(j-1)*r by rw [← pow_succ,Nat.sub_add_cancel hj]]
    exact le_of_eq (by ring)
  have q := size_pos F
  rcases hk.eq_or_lt with hK|hK
  · subst j
    have g := long_rec odd e (by omega) ht hu
    rw [show K+2-1=K+1 by omega] at g
    have c := cap_nonneg (q:=size F) (by linarith [size_ge F]) (K+2)
    have p := mul_le_mul_of_nonneg_left a
      (show 0 ≤ 1 / size F + 2 / size F ^ (K+1) + 1/t * cap (size F) (K+2) by positivity)
    have s := mul_le_mul_of_nonneg_left z (one_div_nonneg.mpr ht.le)
    rw [← mul_assoc (1/t),← mul_assoc (1/t),one_div_mul_cancel ht.ne',one_mul] at s
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
    change beta F n (m+1) ≤ Y at a
    unfold Y at *
    linarith [mul_le_mul_of_nonneg_right last y,mul_le_mul_of_nonneg_right hl y,
      mul_le_mul_of_nonneg_right hl' y]
  have f := simple_rec odd e
  have p := mul_le_mul (cap_small (size_three odd) (show 3 ≤ j+2 by omega)) a
    (beta_nonneg _ _ _) (one_div_nonneg.mpr q.le)
  have w := h (j+1) hK m (by omega)
  rw [pow_succ] at w
  have z' : t*r*Y ≤ 1*r*Y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.le hr.le) y
  unfold Y at *
  linarith [mul_le_mul_of_nonneg_right hl y,mul_nonneg hr.le y]

theorem exp_bound (odd : (2:F) ≠ 0) (hl : 1/size F < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, beta F n (n-1) ≤ C*L^n := by
  have q := size_three odd
  have p := size_pos F
  have l : 0<L := lt_trans (by positivity) hl
  obtain ⟨r,t,hr,hr',ht,hu,w,w'⟩ := params q hl
  obtain ⟨k,hk,last⟩ := last_index q hr t
  obtain ⟨s,hs⟩ := eventually_atTop.mp (early_small q hl hr)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_one_div_atTop_nhds_zero_nat
    (𝕜:=ℝ) |>.eventually_lt_const (show 0<t*r^2 by positivity))
  let N := b+k+s+3
  let C := 1 + 1/(L^N*r^k)
  have c : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have d : 0<C := lt_of_lt_of_le zero_lt_one c
  have a (n) (hn : N≤n) : band F k n r (C*L^n) := by
    induction n,hn using Nat.le_induction with
    | base =>
      intro j hj m _
      apply (beta_le F N m).trans
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hj)
          (pow_nonneg l.le N)) d.le)
      unfold C
      rw [add_mul,one_div_mul_cancel (by positivity : L^N*r^k ≠ 0)]
      exact le_add_of_nonneg_left (by positivity)
    | succ n hn ih =>
      intro j hj m e
      rw [pow_succ,← mul_assoc]
      have g : b+k+s+3 ≤ n := hn
      cases j with
      | zero =>
        rw [pow_zero,mul_one]
        obtain ⟨u,rfl⟩ : ∃ u, n=u+2 := ⟨n-2,by omega⟩
        rw [show m=u+2 by omega]
        apply bottom odd hr w hk (by positivity) ih
        apply (hs (u+3) (by omega)).trans
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) c) hr.le
      | succ i =>
        obtain ⟨u,rfl⟩ : ∃ u, m=u+2 := ⟨m-2,by omega⟩
        apply transfer odd hr w ht hu w' last (by positivity) ih (by omega) hj (by omega)
        simpa using (hb (u+2) (by omega)).le
  refine ⟨C,d,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have g : b+k+s+3 ≤ n := hn
  simpa using a n hn 0 (by omega) (n-1) (by omega)
