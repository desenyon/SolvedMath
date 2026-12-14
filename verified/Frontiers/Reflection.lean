import Frontiers.Double
/-! Condition on all colors in the joining matching. Given the matching
colors the two layers give identical weighted sums. -/
noncomputable section
namespace Cube
open Stars Finset
variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] (G : Host V E) (f : (C → ℕ) → ℝ)

def Z := ∑ x : E → C, ∏ i : V, f (counts G x i)
def layer (y : V → C) := ∑ x : E → C, ∏ i, f (bump (y i) (counts G x i))
def marginal (a : C → ℕ) := ∑ c, f (bump c a)

lemma reflected : Z (double G) f = ∑ y, layer G f y ^ 2 := by
  let e := Equiv.sumArrowEquivProdArrow V (E ⊕ E) C
  let t := Equiv.sumArrowEquivProdArrow E E C
  let F (y : V → C) (x : E → C) := ∏ i, f (bump (y i) (counts G x i))
  have b (y : V → C) :
      (∑ z : E ⊕ E → C, F y (t z).1 * F y (t z).2) = layer G f y ^ 2 := by
    rw [t.sum_comp (fun a => F y a.1 * F y a.2),Fintype.sum_prod_type,sq,layer,sum_mul]
    simp only [mul_sum,F]
  simp_rw [← b]
  rw [← Fintype.sum_prod_type (fun a : (V → C) × (E ⊕ E → C) =>
    F a.1 (t a.2).1 * F a.1 (t a.2).2)]
  apply Fintype.sum_equiv e
  intro x
  rw [Fintype.prod_sum_type]
  simp_rw [left,right];rfl

lemma collapse : (∑ y, layer G f y) = Z G (marginal f) := by
  unfold layer Z marginal
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  exact (Fintype.prod_sum (fun i c => f (bump c (counts G x i)))).symm

theorem doubling : Z G (marginal f) ^ 2 ≤ (Fintype.card C:ℝ) ^ Fintype.card V * Z (double G) f := by
  have b := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (layer G f)
  simpa only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
    Nat.cast_pow,collapse,reflected] using b

def hist {d : ℕ} (x : Fin d → C) (c : C) := ∑ j, if x j = c then 1 else (0:ℕ)
def total (d : ℕ) := ∑ x : Fin d → C, f (hist x)

lemma integrate (d : ℕ) : total f (d+1) = total (marginal f) d := by
  let e := Fin.consEquiv (n:=d) (fun _ => C)
  have b (c : C) (x : Fin d → C) : hist (e (c,x)) = bump c (hist x) := by
    funext a;unfold hist bump
    rw [Fin.sum_univ_succ];simp [e,Fin.consEquiv]
  rw [total,← e.sum_comp (fun x => f (hist x)),Fintype.sum_prod_type,sum_comm]
  simp only [b,total,marginal]
end Cube
