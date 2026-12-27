module
public import C.Row
public import Mathlib.LinearAlgebra.Matrix.Permanent
@[expose] public section
namespace Chir
open Finset Equiv Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def term (M : Matrix I I ℤ) (u : I → Bool) : ℤ :=
  (∏ j, sgn (u j)) * ∏ i, ∑ j, M j i * sgn (u j)

def changeSign (j : I) : Perm (I → Bool) where
  toFun u i := if i = j then !(u i) else u i
  invFun u i := if i = j then !(u i) else u i
  left_inv u := by funext i; by_cases h : i=j <;> simp [h]
  right_inv u := by funext i; by_cases h : i=j <;> simp [h]

theorem sgn_flip (b : Bool) : sgn (!b) = -sgn b := by cases b <;> decide

theorem nohit (M : Matrix I I ℤ) (f : I → I) (j : I) (hj : ∀ i, f i ≠ j) :
    (∑ u : I → Bool, (∏ i, sgn (u i)) * ∏ i, M (f i) i * sgn (u (f i))) = 0 := by
  let F := fun u : I → Bool => (∏ i, sgn (u i)) * ∏ i, M (f i) i * sgn (u (f i))
  have h (u : I → Bool) : F (changeSign j u) = -F u := by
    have g : (∏ i, sgn (changeSign j u i)) = -(∏ i, sgn (u i)) := by
      rw [←mul_prod_erase _ _ (mem_univ j),←mul_prod_erase _ (fun i => sgn (u i)) (mem_univ j),
        show changeSign j u j = !(u j) by simp [changeSign],sgn_flip,neg_mul]
      have g := prod_congr (rfl : (univ.erase j) = _) (fun i hi =>
        show sgn (changeSign j u i) = sgn (u i) by simp [changeSign,(mem_erase.mp hi).1])
      rw [g]
    unfold F
    rw [g,neg_mul]
    simp [changeSign,hj]
  have e := Equiv.sum_comp (changeSign j) F
  simp only [h,sum_neg_distrib] at e
  change ∑ u, F u = 0
  omega

theorem glynn (M : Matrix I I ℤ) :
    (2:ℤ) ^ Fintype.card I * M.permanent = ∑ u, term M u := by
  simp only [term,Fintype.prod_sum (κ:=fun _ => I),mul_sum,permanent]
  rw [sum_comm (s:= @univ (I → Bool) _) (t:= @univ (I → I) _)]
  apply Fintype.sum_of_injective (fun σ : Perm I => (σ : I → I)) (fun _ _ h => Equiv.ext (congrFun h))
  · intro f hf
    have h : ¬ Function.Surjective f := fun hs =>
      hf ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,rfl⟩
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact nohit M f j (fun i h => hj ⟨i,h⟩)
  · intro σ
    have he (u : I → Bool) :
        (∏ i, sgn (u i)) * (∏ i, M (σ i) i * sgn (u (σ i))) = ∏ i, M (σ i) i := by
      rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => sgn (u i)),mul_left_comm,←prod_mul_distrib]
      have p (b : Bool) : sgn b * sgn b = 1 := by cases b <;> decide
      simp [p]
    simp only [he,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]

end Chir
