module
public import K.Expansion
public import K.Base
public import K.Phase
@[expose] public section
noncomputable section
namespace Orbit
open Matrix Finset
open scoped Kronecker ComplexOrder

theorem duplicate (k : ℕ) (hk : 0 < k) :
    ∃ (m : ℕ) (Q : Sq m), m = 6*k ∧ Q.PosSemidef ∧ Q.permanent = 432^k ∧
      (T ⊗ₖ Q).permanent = (T ⊗ₖ B).permanent^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact ⟨6,B,rfl,B_psd,by simpa using bval,by simp⟩
    obtain ⟨m,Q,e,p,x,y⟩ := ih (by omega)
    exact ⟨m+6,append Q B,by omega,append_psd p B_psd,
      by rw [append_per,x,bval,pow_succ],by rw [append_right,y,pow_succ]⟩

theorem extract {m : ℕ} (Q : Sq m) (L p : ℝ)
    (h : (T ⊗ₖ Q).permanent.re < -L * 6^m * p^3) :
    ∃ N, magic m N ∧ (gamma Q N).re < -L * beta m N * p^3 := by
  choose r hr er using t_real
  let w := Matrix.of r
  have f : w.permanent = 6 := by
    apply Complex.ofReal_injective
    rw [←unfold_at_T w er,tval]
    norm_num
  rw [gamma_sum Q T w er,←f,beta_sum,mul_sum,sum_mul] at h
  by_contra! no
  refine h.not_ge (sum_le_sum fun N hn => ?_)
  have q : magic m N := by
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hn
    exact magic_pattern σ
  have b : 0 ≤ mono w N := prod_nonneg fun a _ =>
    prod_nonneg fun c _ => pow_nonneg (hr a c) _
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (no N q) b)

theorem magic_failure (L : ℝ) (hL : 0 < L) :
    ∃ (m : ℕ) (Q : Sq m) (p : ℝ) (N : Counts), 0 < m ∧ Q.PosSemidef ∧
      0 < p ∧ Q.permanent = ↑p ∧ magic m N ∧ (gamma Q N).re < -L * beta m N * p^3 := by
  obtain ⟨k,hk,g⟩ := neg_mult (T ⊗ₖ B).permanent (by rw [tb]; norm_num)
    (r:=6^6*432^3) (by norm_num) (by rw [tb];norm_num) hL
  obtain ⟨m,Q,e,h,a,c⟩ := duplicate k hk
  have f : (T ⊗ₖ Q).permanent.re < -L * 6^m * ((432:ℝ)^k)^3 := by
    rw [c,e]
    refine g.trans_eq ?_
    rw [mul_pow,pow_mul,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 3 k]
    ring
  obtain ⟨N,hN,b⟩ := extract Q L _ f
  exact ⟨m,Q,432^k,N,by omega,h,by positivity,by rw [a];push_cast;rfl,hN,b⟩
end Orbit
