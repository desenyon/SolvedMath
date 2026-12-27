module
public import M.Order
public import M.Fill

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

def unused (y : I → ℝ) (τ : Perm I) (j : I) :=
  ∑ l, if τ j ≤ τ l then y l else 0

theorem exposure_rank (y : I → ℝ) :
    exposure y = mean fun τ : Perm I => ∑ j, y j * log (unused y τ j) := by
  rw [exposure,←mean_perm (Equiv.inv (Perm I)) (fun τ => ∑ j, y j * log (unused y τ j))]
  apply mean_congr
  intro τ
  apply Fintype.sum_equiv τ
  intro k
  have e : mass y τ k = unused y τ⁻¹ (τ k) := by
    apply Fintype.sum_equiv τ
    intro i
    simp [Perm.inv_def]
  rw [e]; rfl

theorem sum3 {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f : I → ℝ) (hf : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) :
    ∑ i, f i = f a + f b + f c := by
  have hb : b ∈ univ.erase a := by simp [ab.symm]
  have hc : c ∈ (univ.erase a).erase b := by simp [ac.symm,bc.symm]
  rw [←add_sum_erase univ _ (mem_univ a),←add_sum_erase _ _ hb,
    sum_eq_single_of_mem c hc,add_assoc]
  intro i hi ne
  simp only [mem_erase] at hi
  exact hf i hi.2.1 hi.1 ne

theorem single_exposure {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {y : I → ℝ} (hy : ∀ i, i ≠ a → i ≠ b → i ≠ c → y i = 0)
    (h : y a + y b + y c = 1) :
    mean (fun τ : Perm I => y a * log (unused y τ a)) =
    y a * (log (y a+y c) + log (y a+y b) + 2*log (y a))/6 := by
  rw [mean_mul]
  have eq (τ : Perm I) : unused y τ a =
      y a + (if τ a ≤ τ b then y b else 0) + (if τ a ≤ τ c then y c else 0) := by
    unfold unused
    rw [sum3 ab ac bc]
    · simp
    · intro i ia ib ic; simp [hy i ia ib ic]
  simp only [eq,log_triple ab ac bc,h,log_one]
  ring

def tri (x y z : ℝ) :=
  (xl x + xl y + xl z)/3 + (xl (x+y) + xl (x+z) + xl (y+z))/6

theorem exposure_three {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {y : I → ℝ} (hy : ∀ i, i ≠ a → i ≠ b → i ≠ c → y i = 0)
    (h : y a + y b + y c = 1) :
    exposure y = tri (y a) (y b) (y c) := by
  rw [exposure_rank,mean_sum,sum3 ab ac bc]
  · rw [single_exposure ab ac bc hy h,
      single_exposure ab.symm bc ac (fun i ib ia ic => hy i ia ib ic) (by linarith),
      single_exposure ac.symm bc.symm ab (fun i ic ia ib => hy i ia ib ic) (by linarith)]
    rw [add_comm (y b) (y a),add_comm (y c) (y a),add_comm (y c) (y b)]
    unfold tri xl
    ring
  · intro i ia ib ic
    simp only [hy i ia ib ic,zero_mul,mean_const]

end Modulus
