module
public import M.Spin

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
variable {K R : Type} [Fintype K] [DecidableEq K]
local notation "P" => project (K:=K) id

theorem omit_phase (F a : (K → D) → ℂ) (e : Perm K)
    (ha : ∀ x, a (x ∘ e) = a x) (hf : ∀ x, F (x ∘ e) = a x * F x) :
    P F = P (fun x => if a x = 1 then F x else 0) := by
  classical
  let G := fun x => F x / (1 - a x)
  have eq (x : K → D) : F x =
      (if a x = 1 then F x else 0) + (G x - G (x ∘ e)) := by
    unfold G
    rw [ha,hf]
    split
    next h => rw [h,one_mul,sub_self,add_zero]
    next h =>
      have ne : 1 - a x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      field_simp
      ring
  funext y
  have cancel : ∑ σ : Perm K, G ((y ∘ σ) ∘ e) = ∑ σ : Perm K, G (y ∘ σ) :=
    Equiv.sum_comp (Equiv.mulRight e) (fun σ => G (y ∘ σ))
  simp only [project,id_eq]
  conv_lhs => arg 2; ext σ; rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,cancel,sub_self,add_zero]

theorem sieve (F : (K → D) → ℂ) (a : R → (K → D) → ℂ) (e : R → Perm K)
    (ha : ∀ r t x, a t (x ∘ e r) = a t x) (hf : ∀ r x, F (x ∘ e r) = a r x * F x)
    (U : Finset R) : P F = P (fun x => if ∀ r ∈ U, a r x = 1 then F x else 0) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert t U ht ih =>
    rw [ih]
    let G := fun x => if ∀ r ∈ U, a r x = 1 then F x else 0
    have hg (x : K → D) : G (x ∘ e t) = a t x * G x := by
      simp only [G,ha,hf]
      split <;> simp
    rw [omit_phase G (a t) (e t) (ha t t) hg]
    congr 1
    funext x
    simp only [G,forall_mem_insert]
    split_ifs <;> grind

end Remainder
