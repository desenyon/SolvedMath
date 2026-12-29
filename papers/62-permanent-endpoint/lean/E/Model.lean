module
public import E.Finite

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
open scoped Classical

structure Parameters where
  c : ℝ
  a : ℝ
  C : ℝ
  R : ℝ
  g : ℝ
  cp : 0 < c
  cu : c ≤ 1/4
  ap : 0 < a
  au : 10^6*a ≤ c
  rp : 10^16 ≤ R
  big : 10^6 ≤ C
  huge : exp 400 ≤ a*C
  gt : 1 ≤ g

def layout (P : Parameters) (N L : ℝ) : Data :=
  ⟨N,L/N,P.g,P.c,P.a,P.C,P.R,L,32*L^5,N/(100*L^2),1/L⟩

def model (P : Parameters) (N : ℝ) : Data := layout P N (log N+P.g)

theorem sparse_ready (P : Parameters) {N L : ℝ} (n : 1 ≤ N) (v : L = log N+P.g)
    (k : P.C ≤ L) (big : 10^6*L^8 ≤ N) (tiny : exp (P.a*P.g) ≤ P.a*L) :
    Ready (layout P N L) := by
  have a : 1 ≤ L := by linarith [P.big]
  have p : 0 < N := by linarith
  have q : 0 < L := by linarith
  have y : L ≤ L^5 := by simpa only [pow_one] using
    (pow_le_pow_right₀ a (by decide : 1 ≤ (5:ℕ)))
  have h (i : ℕ) (b : i ≤ 8) : L^i ≤ L^8 := pow_le_pow_right₀ a b
  have z := pow_pos q 8
  refine ⟨P.cp,P.cu,P.ap,P.au,P.rp,P.big,P.huge,k,n,div_pos q p,
    div_mul_cancel₀ _ p.ne',v,P.gt,?_,?_,?_,?_,?_,?_,?_,?_,one_div_pos.mpr q,?_,?_,tiny⟩
  · change 1000 ≤ 32*L^5
    linarith only [y,k,P.big]
  · change L ≤ 32*L^5
    linarith
  · change exp (-((1/L^2)^2/8)*(32*L^5/2)) ≤ 1/N^2
    rw [show -((1/L^2)^2/8)*(32*L^5/2) = -(2*L) by field_simp;ring,
      exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,Real.log_pow]
    push_cast
    linarith [P.gt]
  · change 2*(L/N)*(32*L^5)*L^2 ≤ 1
    field_simp
    linarith only [big,z]
  · change 16*L^2*(32*L^5) < N
    linarith only [big,h 7 (by decide),z]
  · change 1 ≤ N/(100*L^2)
    field_simp
    linarith only [big,h 2 (by decide),z]
  · change N^2*(L/N) ≤ (N/(100*L^2))^2
    field_simp
    linarith only [big,h 5 (by decide),z]
  · change 3*(L/N)*(N/(100*L^2))*L ≤ 1
    field_simp
    norm_num
  · change 1/L ≤ 1
    rw [div_le_iff₀ q];linarith
  change 4*((1+1/L)*(L/N))*(N/(100*L^2)) ≤ 1/L/2
  field_simp
  linarith only [a]
