import Stars.Weights
namespace Stars
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
private theorem compare (s : Finset E) (a b : E → V) (d : V → Bool) :
    (av fun x : V → Bool => ∏ e ∈ s,
      wt (x (a e)) (x (b e)) * wt (shift d x (a e)) (shift d x (b e))) ≤
    (av fun x : V → Bool => ∏ e ∈ s,
      wt (x (a e)) (shift d x (b e)) * wt (x (b e)) (shift d x (a e))) := by
  let C (x : V → Bool) (e : E) := chi (d (a e)) (d (b e)) (x (a e)) (x (b e))
  let W (x : V → Bool) (e : E) := base (d (a e)) (d (b e)) (x (a e)) (x (b e))
  let val (z : ℝ) := av fun x => ∏ e ∈ s, (z * C x e + W x e)
  have expansion (z : ℝ) : val z =
      ∑ t ∈ s.powerset, z ^ t.card * av (fun x =>
        (∏ e ∈ t, C x e) * ∏ e ∈ s \ t, W x e) := by
    simp only [val, prod_add, prod_mul_distrib, prod_const, mul_assoc]
    rw [av_sum]; simp only [av_mul]
  simp only [shift, same, cross]
  change val (-2/3) ≤ val (2/3)
  rw [expansion, expansion]
  refine sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right ?_ ?_)
  · exact le_trans (le_abs_self _) (by rw [abs_pow, show |(-2/3:ℝ)| = 2/3 by norm_num])
  let F (x : V → Bool) := (∏ e ∈ t, C x e) * ∏ e ∈ s \ t, W x e
  by_cases h : ∀ y, 0 ≤ ∏ e ∈ t, C y e
  · exact av_nn fun y => mul_nonneg (h y) (prod_nonneg fun _ _ => base_pos ..)
  push_neg at h
  obtain ⟨y, hy⟩ := h
  let z (i : V) := d i && y i
  have hf (x : V → Bool) : F (shift z x) = (∏ e ∈ t, C y e) * F x := by
    simp only [F, C, W, shift, z, chi_mul, base_invar, prod_mul_distrib, mul_assoc]
  have he := av_shift z F
  simp_rw [hf, av_mul] at he
  change 0 ≤ av F
  by_contra! hn
  exact not_lt_of_ge (he.trans_lt hn).le (mul_pos_of_neg_of_neg hy hn)

theorem cover (s : Finset E) (a b : E → V) : Z s a b ^ 2 ≤ double s a b := by
  let g (x : V → Bool) := ∏ e ∈ s, wt (x (a e)) (x (b e))
  let k (x y : V → Bool) := ∏ e ∈ s, wt (x (a e)) (y (b e)) * wt (x (b e)) (y (a e))
  have reindex (f : (V → Bool) → (V → Bool) → ℝ) :
      (av fun x => av (f x)) = av fun d => av fun x => f x (shift d x) := by
    rw [av_swap (fun d x => f x (shift d x))]
    refine cong fun x => ?_
    have h (d : V → Bool) : shift d x = shift x d := by
      funext i; simp [shift, Bool.xor_comm]
    simp_rw [h]; exact (av_shift x (f x)).symm
  change (av g)^2 ≤ av (fun x => av (k x))
  rw [sq, ← av_rmul, show (fun x => g x * av g) = (fun x => av fun y => g x * g y)
    from funext fun _ => (av_mul _ g).symm, reindex (fun x y => g x * g y), reindex k]
  apply av_mono
  intro d
  simp only [g, k, ← prod_mul_distrib]
  exact compare s a b d
end Stars
