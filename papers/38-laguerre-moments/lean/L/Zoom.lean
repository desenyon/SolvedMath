module
public import L.PeakEngine
@[expose] public section
noncomputable section
namespace Lag.Pack
open Real Finset

def coefficient (x : ℝ) (i : ℕ) := x^i / (i.factorial:ℝ)
def partialExp (x : ℝ) (i : ℕ) := ∑ m ∈ range i, coefficient x m

theorem exp_tail {x : ℝ} (h : |x| ≤ 1) :
    ∃ v : ℝ, |v| ≤ 2 ∧ partialExp x 16 + coefficient x 16*v = exp x := by
  have he : |exp x - partialExp x 16| ≤ |coefficient x 16| *2 := by
    apply (Real.exp_bound h (n:=16) (by decide)).trans
    rw [coefficient,abs_div,abs_pow,Nat.abs_cast]
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  by_cases hz : coefficient x 16 = 0
  · rw [hz,abs_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at he
    exact ⟨0,by norm_num,by rw [mul_zero,add_zero,he]⟩
  refine ⟨(exp x-partialExp x 16)/coefficient x 16,?_,?_⟩
  · rw [abs_div,div_le_iff₀ (abs_pos.mpr hz),mul_comm]
    exact he
  rw [mul_div_cancel₀ _ hz,add_sub_cancel]

theorem exp_recur (x v : ℝ) (i : ℕ) :
    partialExp x i + coefficient x i*(1+(1/((i:ℝ)+1))*(x*v)) =
    partialExp x (i+1) + coefficient x (i+1)*v := by
  rw [partialExp,partialExp,sum_range_succ]
  unfold coefficient
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

variable {s : ℕ → ℝ} (hs : Model keep s) {a : Box} {x : ℝ}
include hs

theorem exp_approx (ha : Rep s a x) (hx : |x| ≤ 1) (i n : ℕ) (h : i+n=16) :
    ∃ v, Rep s (expStep a i n) v ∧ partialExp x i + coefficient x i*v = exp x := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at h
    subst i
    obtain ⟨v,hv,he⟩ := exp_tail hx
    exact ⟨v,rep_wide hs (by simpa using hv),he⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih (i+1) (by omega)
    have ht : Rep s (frac 1 (i+1)) (1/((i:ℝ)+1)) := by
      simpa using rep_frac hs 1 (i+1) (by omega)
    exact ⟨_,(one_rep hs).add (ht.mul hs (ha.mul hs hv)),(exp_recur x v i).trans he⟩

theorem square_rep (ha : Rep s a (exp x)) (n : ℕ) :
    Rep s (squareUp a n) (exp (2^n*x)) := by
  induction n with
  | zero => simpa [squareUp] using ha
  | succ n ih =>
    rw [squareUp,show (2:ℝ)^(n+1)*x = 2^n*x+2^n*x by ring,exp_add]
    exact ih.mul hs ih

theorem exp_neg_rep (ha : Rep s a x) (hx : |x| ≤ 32) : Rep s (expNeg a) (exp (-x)) := by
  have hd : Rep s (fixed 1 32) (1/32) := by
    simpa using rep_fixed hs (m:=1) (n:=32) (by decide) (by decide)
  have hz : |-x*(1/32)| ≤ 1 := by rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/32)];linarith
  obtain ⟨v,hv,he⟩ := exp_approx hs ((rep_neg hs ha).mul hs hd) hz 0 16 rfl
  simp [partialExp,coefficient] at he
  rw [he] at hv
  have h := square_rep hs hv 5
  rw [show (2:ℝ)^5*(-(x*32⁻¹)) = -x by ring] at h
  exact h
end Lag.Pack
