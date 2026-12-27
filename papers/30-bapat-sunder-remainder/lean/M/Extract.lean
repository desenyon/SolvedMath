module
public import M.Mark

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
variable {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] in
def pick (i : K) : Perm (K → D) :=
  piCongrRight (fun j => if j = i then swap (0:D) 2 else Equiv.refl D)

omit [Fintype K] in
theorem pick_apply (i j : K) (x : K → D) :
    pick i x j = if j = i then swap (0:D) 2 (x j) else x j := by
  change (if j = i then swap (0:D) 2 else Equiv.refl D) (x j) = _
  split <;> rfl

omit [Fintype K] in
theorem pick_comp (x : K → D) (σ : Perm K) (i : K) :
    (pick (σ i) x) ∘ σ = pick i (x ∘ σ) := by
  funext j
  simp only [Function.comp_apply,pick_apply,Equiv.apply_eq_iff_eq]

def extractW (G : K × (K → D) → ℂ) (x : K → D) :=
  ∑ i : K, if x i = 0 then G (i,pick i x) else 0

omit [DecidableEq K] in
theorem sum_square (f : K → ℂ) : ‖∑ i, f i‖^2 ≤ (Fintype.card K:ℝ) * ∑ i, ‖f i‖^2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset K) (fun _ => (1:ℝ)) (fun i => ‖f i‖)

theorem extract_bound (G : K × (K → D) → ℂ) :
    size (extractW G)^2 ≤ (Fintype.card K:ℝ) * size G ^ 2 := by
  rw [size_sq,size_sq,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x : K → D, (Fintype.card K:ℝ) * ∑ i, ‖G (i,pick i x)‖^2 := by
      apply sum_le_sum
      intro x _
      refine le_trans (sum_square _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_rfl
      · simp
    _ = _ := by
      rw [←mul_sum,sum_comm]
      congr 1
      exact sum_congr rfl fun i _ => Equiv.sum_comp (pick i) (fun x => ‖G (i,x)‖^2)

def picked (V : K → D → ℂ) (t : K → ℂ) (x : K → D) :=
  ∑ i, if x i = 0 then t i * word V (pick i x) else 0

theorem extract_mark (V : K → D → ℂ) (t : K → ℂ) :
    extractW (mark V t) = project id (picked V t) := by
  funext x
  unfold extractW mark project picked
  simp only [ite_sum_zero,id_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  symm
  apply Fintype.sum_equiv σ
  intro i
  simp only [flag,symm_apply_apply,pick_comp,Function.comp_apply]

theorem extract_gram (V : K → D → ℂ) (t : K → ℂ) :
    size (project id (picked V t))^2 ≤
      (Fintype.card K:ℝ) * (fac (Fintype.card K) * (quad (gram V) t).re) := by
  rw [←extract_mark,←mark_gram]
  exact extract_bound _

end Remainder
