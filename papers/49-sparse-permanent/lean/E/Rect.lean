module
public import E.Character
public import E.Gain

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F G I : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Fintype G]
    [Fintype I] [DecidableEq I] [Nonempty I] (M : Mix F)

def damp (t : ℝ) (k : ℕ) := t * k / (32 * (2+t*((k:ℝ)+1)))
def remErr (t n : ℝ) := exp (-(t*n/8))

theorem packed (p : I → Dist F) (hp : ∀ i, Allowed M (p i)) (v : I → G)
    (hl : 16 ≤ M.t * size I) {k : ℕ} (S : Finset I) (hs : S.card = k+1)
    (g : k * (size G * hits v) ≤ 32 * ∑ i ∈ S, hitCost v i) :
    size I ^ 2 * pr (joint p) (fun x => lin v x = 0) ≤
      (1-damp M.t k)*hits v + size I^2 * remErr M.t (size I) := by
  have b (χ : CharF G) : size I ^ 2 * probe p v 0 χ ≤
      amp v χ - (M.t/(2+M.t*S.card)) * (amp v χ * countHit v χ S) +
      size I ^ 2 * exp (-(M.t * size I/8)) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (probe_bound M p hp v 0 χ))
      (sq_nonneg _)).trans (amp_bound v χ S M.pos hl)
  have e : ∑ χ : CharF G, amp v χ * countHit v χ S = ∑ i ∈ S, hitCost v i := by
    simp only [countHit,hitCost,mul_sum]
    rw [sum_comm]
  have w := sum_le_sum (s:=univ) fun χ _ => b χ
  rw [← mul_sum,probe_sum,sum_add_distrib,sum_sub_distrib,amp_sum,← mul_sum,e,
    sum_const,nsmul_eq_mul,card_univ,AddChar.card_eq,hs,Nat.cast_add,Nat.cast_one] at w
  apply le_of_mul_le_mul_left _ (size_pos G)
  have d : 0 ≤ M.t/(2+M.t*((k:ℝ)+1)) := by have := M.pos; positivity
  unfold remErr damp
  rw [show (Fintype.card G:ℝ) = size G by rfl] at w
  rw [show M.t*k/(32*(2+M.t*((k:ℝ)+1))) = (M.t/(2+M.t*((k:ℝ)+1))) * k / 32 by have := M.pos; field_simp]
  linarith only [w,mul_le_mul_of_nonneg_left g d]

variable {n m k : ℕ}
omit [Fintype F] in
theorem lin_out (A : Arr F n m) (x : V F n) : lin (feat A) x = out A x := by
  funext r
  simp only [lin,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,feat,out,expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (r j) (mem_univ _)]
  · simp [basisAt]
  intro i _ h
  simp [basisAt,h]

theorem rect_cost (odd : (2:F) ≠ 0) (A : Arr F n m) (p : Fin n → Dist F)
    (hp : ∀ i, Allowed M (p i)) (e : m+(k+1)=n) (hl : 16 ≤ M.t * n) :
    (n:ℝ)^2 * pr (joint p) (fun x => Bad (add x A)) ≤
      (1-damp M.t k)*hits (feat A) + damp M.t k*((n:ℝ)^2 * ind (Bad A)) +
      (n:ℝ)^2 * remErr M.t n := by
  by_cases h : Bad A
  · have a : hits (feat A) = (n:ℝ)^2 := by
      have z (i : Fin n) : feat A i = 0 := (out_bad A _).mpr (h.cons _)
      simp [hits,z,pow_two]
    rw [yes h,a,mul_one]
    have w : 0 ≤ remErr M.t n := (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (pr_le (joint p) (fun x => Bad (add x A)))
      (sq_nonneg (n:ℝ)), mul_nonneg (sq_nonneg (n:ℝ)) w]
  rw [no h,mul_zero,mul_zero,_root_.add_zero]
  obtain ⟨S,s,g⟩ := pivot_gain odd h e
  have : NeZero n := ⟨by omega⟩
  have r : size (Fin n) = (n:ℝ) := by simp [size]
  simpa only [r,lin_out,out_bad] using packed M p hp (feat A) (by rw [r];exact hl) S s g
