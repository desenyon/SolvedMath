module
public import M.Gain

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

structure Law (I : Type) [Fintype I] [LinearOrder I] where
  w : Perm I → ℝ
  nn : ∀ σ, 0 ≤ w σ
  total : ∑ σ, w σ = 1

namespace Law
variable (L : Law I)

def avg (f : Perm I → ℝ) := ∑ σ, L.w σ * f σ

theorem congr_avg {f g : Perm I → ℝ} (h : ∀ σ, f σ = g σ) : L.avg f = L.avg g :=
  congrArg L.avg (funext h)

theorem mono {f g : Perm I → ℝ} (h : ∀ σ, f σ ≤ g σ) : L.avg f ≤ L.avg g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (L.nn σ)

theorem avg_const (a : ℝ) : L.avg (fun _ => a) = a := by
  rw [avg,←sum_mul,L.total,one_mul]

theorem avg_sum {J : Type} [Fintype J] (f : Perm I → J → ℝ) :
    L.avg (fun σ => ∑ j, f σ j) = ∑ j, L.avg fun σ => f σ j := by
  simp only [avg,mul_sum]; rw [sum_comm]

theorem avg_add (f g : Perm I → ℝ) :
    L.avg (fun σ => f σ + g σ) = L.avg f + L.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : Perm I → ℝ) :
    L.avg (fun σ => f σ - g σ) = L.avg f - L.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : Perm I → ℝ) :
    L.avg (fun σ => a * f σ) = a * L.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mean (f : Perm I → Perm I → ℝ) :
    mean (fun τ => L.avg (f τ)) = L.avg (fun σ => mean fun τ => f τ σ) := by
  simp only [avg,mean_sum,mean_mul]

def p (i j : I) := L.avg fun σ => if σ i = j then 1 else 0

theorem p_nn (i j : I) : 0 ≤ L.p i j := by
  apply sum_nonneg
  intro σ _
  apply mul_nonneg (L.nn σ)
  dsimp only; split <;> norm_num

theorem p_pos (σ : Perm I) (h : 0 < L.w σ) (i : I) : 0 < L.p i (σ i) := by
  apply sum_pos'
  · intro ρ _
    apply mul_nonneg (L.nn ρ)
    dsimp only; split <;> norm_num
  · exact ⟨σ,mem_univ _,by simpa using h⟩

theorem marginal (i : I) (f : I → ℝ) :
    L.avg (fun σ => f (σ i)) = ∑ j, L.p i j * f j := by
  simp only [avg,p,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp [mul_ite,ite_mul]

theorem p_sum (i : I) : ∑ j, L.p i j = 1 := by
  simpa only [avg_const,mul_one] using (L.marginal i (fun _ => 1)).symm

theorem stock_average (i : I) (y : I → ℝ) (σ : Perm I) :
    mean (fun τ => log (stock y τ σ i)) =
    mean (fun τ => log (unused y τ (σ i))) := by
  rw [←mean_order σ⁻¹ (fun τ => log (unused y τ (σ i)))]
  apply mean_congr
  intro τ
  simp only [stock,available,free,unused,Perm.mul_apply,Perm.inv_def,symm_apply_apply]
  rfl

theorem exposure_mean (i : I) :
    mean (fun τ => L.avg (fun σ => log (stock (L.p i) τ σ i))) = exposure (L.p i) := by
  rw [avg_mean]
  simp only [stock_average]
  rw [L.marginal i (fun j => mean fun τ => log (unused (L.p i) τ j)),exposure_rank,mean_sum]
  simp only [mean_mul]

def reward (B : ∀ τ : Perm I, Bet τ) (i : I) :=
  L.avg fun σ => mean fun τ => gain (L.p i) τ σ i ((B τ).d σ i)

theorem entropy (B : ∀ τ : Perm I, Bet τ) :
    ∑ i, ((∑ j, xl (L.p i j)) - exposure (L.p i) + L.reward B i) ≤
      L.avg (fun σ => log (L.w σ)) := by
  have e (τ : Perm I) :
      L.avg (fun σ => ∑ i, (log (L.p i (σ i)) - log (stock (L.p i) τ σ i) +
      gain (L.p i) τ σ i ((B τ).d σ i))) ≤ L.avg (fun σ => log (L.w σ)) := by
    rw [←sub_nonpos,←L.avg_sub]
    exact (B τ).cost L.p_nn L.nn L.total L.p_pos
  have h := mean_mono e
  rw [mean_const] at h
  simp only [avg_sum,avg_add,avg_sub,mean_sum,mean_add,mean_sub,mean_const,exposure_mean] at h
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  rw [avg_mean,L.marginal i (fun j => log (L.p i j))]
  exact le_rfl

end Law
end Modulus
