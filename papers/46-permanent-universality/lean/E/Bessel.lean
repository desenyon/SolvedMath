module
public import E.Dist

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {X I Y : Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I]
    (l : I → Dist X) (f : (I → X) → ℝ)

theorem resample_one (i : I) (g : (I → X) → ℝ) :
    avg (joint l) g = avg (joint l) (fun x => avg (l i) (fun a => g (update x i a))) := by
  simpa using (resample l i (fun x _ => g x)).symm

theorem cond_avg (i : I) : avg (l i) (cond l f i) = avg (joint l) f := by
  unfold cond
  rw [avg_comm,resample_one l i f]

def drift (i : I) (a : X) := cond l f i a - avg (joint l) f

theorem centered (i : I) : avg (l i) (drift l f i) = 0 := by
  unfold drift
  rw [avg_sub,avg_const,cond_avg,sub_self]

theorem drift_orth {i j : I} (h : i ≠ j) :
    avg (joint l) (fun x => drift l f i (x i) * drift l f j (x j)) = 0 := by
  rw [resample_one l i]
  simp only [update_self,update_of_ne h.symm,avg_rmul,centered,zero_mul,avg_const]

def cost (i : I) := avg (l i) (fun a => drift l f i a ^ 2)

theorem drift_diag (i : I) :
    avg (joint l) (fun x => drift l f i (x i) * drift l f i (x i)) = cost l f i := by
  rw [resample_one l i]
  simp only [update_self,avg_const,cost,sq]

theorem drift_inner (i : I) :
    avg (joint l) (fun x => f x * drift l f i (x i)) = cost l f i := by
  rw [resample_one l i,avg_comm]
  simp only [update_self,avg_rmul]
  change avg (l i) (fun a => cond l f i a * drift l f i a) = _
  calc
    _ = avg (l i) (fun a => drift l f i a ^ 2 + avg (joint l) f * drift l f i a) := by
      apply avg_eq
      intro a
      unfold drift
      ring
    _ = _ := by rw [avg_add,avg_mul,centered,mul_zero,_root_.add_zero]; rfl

theorem bessel :
    ∑ i, cost l f i ≤ avg (joint l) (fun x => f x ^ 2) := by
  let G (x : I → X) := ∑ i, drift l f i (x i)
  have h₁ : avg (joint l) (fun x => f x * G x) = ∑ i, cost l f i := by
    simp only [G,mul_sum,avg_sum,drift_inner]
  have h₂ : avg (joint l) (fun x => G x * G x) = ∑ i, cost l f i := by
    simp only [G,sum_mul,mul_sum,avg_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i,drift_diag]
    · intro j _ h
      exact drift_orth l f h
    simp
  have h : 0 ≤ avg (joint l) (fun x => f x ^ 2 - 2 * (f x * G x) + G x * G x) :=
    avg_nonneg _ fun x => by nlinarith [sq_nonneg (f x - G x)]
  rw [avg_add,avg_sub,avg_mul,h₁,h₂] at h
  linarith

def mass (p : Dist X) (g : X → Y) (y : Y) := pr p (fun x => g x = y)

variable (g : (I → X) → Y)
def energy (i : I) := ∑ y, cost l (fun x => ind (g x = y)) i

theorem cost_nonneg (i : I) : 0 ≤ cost l f i :=
  avg_nonneg _ fun _ => sq_nonneg _

theorem energy_nonneg (i : I) : 0 ≤ energy l g i :=
  sum_nonneg fun _ _ => cost_nonneg _ _ _

theorem sum_energy : ∑ i, energy l g i ≤ 1 := by
  unfold energy
  rw [sum_comm,← pr_label (joint l) g]
  apply sum_le_sum
  intro y _
  apply (bessel l (fun x => ind (g x = y))).trans
  apply avg_le
  intro x
  by_cases h : g x = y <;> simp [ind,h]

theorem energy_lower (i : I) (a : X) (y : Y) :
    (l i).wt a * drift l (fun x => ind (g x = y)) i a ^ 2 ≤ energy l g i := by
  let u (z : Y) (x : I → X) := ind (g x = z)
  have h : cost l (u y) i ≤ energy l g i :=
    single_le_sum (f:=fun z => cost l (u z) i) (fun z _ => cost_nonneg _ _ _) (mem_univ y)
  exact le_trans (single_le_sum (f:=fun b => (l i).wt b * drift l (u y) i b ^ 2)
    (fun b _ => mul_nonneg ((l i).pos _) (sq_nonneg _)) (mem_univ a)) h
