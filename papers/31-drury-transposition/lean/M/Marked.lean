module
public import M.Kernel
public import M.Ratio

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Real
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def extend (d : D) (x : I → D) : Option I → D := fun i => Option.elim i d x
def augment (V : I → D → ℂ) : Option I → D → ℂ :=
  fun i => Option.elim i (fun d => if d = 2 then 1 else 0) V

def weight (x : I → D) : ℝ := √((count x 2:ℝ) + 1)
def weighted (V : I → D → ℂ) (x : I → D) := (weight x:ℂ) * word V x

theorem augment_word (V : I → D → ℂ) (d : D) (x : I → D) :
    word (augment V) (extend d x) = if d = 2 then word V x else 0 := by
  rw [word,Fintype.prod_option]
  change (if d = 2 then (1:ℂ) else 0) * word V x = _
  split <;> simp

theorem extend_sum [DecidableEq I] (F : (Option I → D) → ℂ) :
    ∑ x, F x = ∑ d, ∑ x, F (extend d x) := by
  let e : (Option I → D) ≃ D × (I → D) := piOptionEquivProd (β:=fun _ => D)
  rw [←Equiv.sum_comp e.symm F,Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => congrArg F ?_
  funext i; cases i <;> rfl

theorem extend_count (x : I → D) (d : D) :
    count (extend 2 x) d = (if 2=d then 1 else 0) + count x d := by
  rw [count,Fintype.sum_option]
  rfl

variable [DecidableEq I]

theorem more_matches (x y : I → D) :
    (Fintype.card {σ : Perm (Option I) // extend 2 y = extend 2 x ∘ σ}:ℂ) =
      ((count x 2:ℂ)+1) * (Fintype.card {σ : Perm I // y = x ∘ σ}:ℂ) := by
  rw [match_card,match_card]
  simp only [←count_card,extend_count,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (if 0 + count y 0 = 0 + count x 0 then ((0+count y 0).factorial:ℂ) else 0) *
    ((if 0 + count y 1 = 0 + count x 1 then ((0+count y 1).factorial:ℂ) else 0) *
     (if 1 + count y 2 = 1 + count x 2 then ((1+count y 2).factorial:ℂ) else 0)) = ((count x 2:ℂ)+1) *
    ((if count y 0 = count x 0 then ((count y 0).factorial:ℂ) else 0) *
      ((if count y 1 = count x 1 then ((count y 1).factorial:ℂ) else 0) *
       (if count y 2 = count x 2 then ((count y 2).factorial:ℂ) else 0)))
  by_cases h : count y 2 = count x 2
  · simp only [zero_add,h,↓reduceIte,add_comm 1 (count x 2),Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · simp [h]

theorem project_more (V : I → D → ℂ) (x : I → D) :
    project id (word (augment V)) (extend 2 x) =
      ((count x 2:ℂ)+1) * project id (word V) x := by
  simp only [project,id_eq,←sum_matches]
  rw [extend_sum]
  simp only [augment_word,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',
    mem_univ,↓reduceIte,more_matches,mul_sum,mul_assoc]

theorem marked_permanent (V : I → D → ℂ) :
    (gram (augment V)).permanent = symmSum (weighted V) := by
  rw [gram_sum,symmSum,pairingSum,extend_sum]
  simp only [augment_word,apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,
    sum_ite_eq',mem_univ,↓reduceIte,project_more]
  rw [symmSum,pairingSum]
  apply sum_congr rfl
  intro x _
  have e : project id (weighted V) x = (weight x:ℂ) * project id (word V) x := by
    simp only [project,id_eq,weighted,weight,count_comp,mul_sum]
  have h : (weight x:ℂ)^2 = (count x 2:ℂ)+1 := by
    rw [weight,←Complex.ofReal_pow,sq_sqrt (by positivity)]; push_cast; rfl
  rw [e,weighted,map_mul,Complex.conj_ofReal,←h]; ring

end Remainder
