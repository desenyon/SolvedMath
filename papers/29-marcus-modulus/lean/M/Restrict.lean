module
public import M.Ratio
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Matrix Finset Sum
open scoped ComplexConjugate
variable {I J K D : Type} [Fintype D] {V : I × Bool → D → ℂ}

def selectV (V : I × Bool → D → ℂ) (e : K → I) := fun z : K × Bool => V (e z.1,z.2)

theorem frame.select (h : frame V) (e : K → I) : frame (selectV V e) :=
  fun i => h (e i)

theorem mod_select (V : I × Bool → D → ℂ) (e : K → I) :
    modulusP (gram (selectV V e)) = (modulusP (gram V)).submatrix e e := rfl

theorem frame.cor (h : frame V) : Cor (modulusP (gram V)) :=
  ⟨mod_diag h,fun i j => norm_nonneg (outerP (gram V) i j),mod_sym _,mod_le h⟩

theorem frame.entry (h : frame V) (i : I) (a b : Bool) :
    gram V (i,a) (i,b) = if a = b then 1 else 0 := by
  change blk (gram V) i i a b = _
  rw [h i,one_apply]

theorem frame.singleton (h : frame V) (i : I) :
    gram (selectV V (fun _ : Unit => i)) = 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩ : 1
  change gram V (i,x) (i,y) = _
  rw [h.entry,one_apply]
  cases a; cases b
  simp

def enum4 : Fin 4 ≃ Bool × Bool where
  toFun := ![(false,false),(false,true),(true,false),(true,true)]
  invFun z := if z.1 then if z.2 then 3 else 2 else if z.2 then 1 else 0
  left_inv := by decide
  right_inv := by decide

theorem frame.table (h : frame V) (i j : I) :
    (gram (selectV V (pick i j))).submatrix enum4 enum4 =
      four (gram V (i,false) (j,false)) (gram V (i,false) (j,true))
        (gram V (i,true) (j,false)) (gram V (i,true) (j,true)) := by
  have chk (a b : Bool) : gram V (j,a) (i,b) = conj (gram V (i,b) (j,a)) := mirror _ _ _
  have e : (gram (selectV V (pick i j))).submatrix enum4 enum4 =
      (gram V).submatrix (fun k => (pick i j (enum4 k).1,(enum4 k).2))
        (fun k => (pick i j (enum4 k).1,(enum4 k).2)) := rfl
  rw [e]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> norm_num [submatrix_apply,enum4,pick,four,-gram_apply,h.entry,chk]

theorem frame.two (h : frame V) (i j : I) :
    (1+modulusP (gram V) i j)^2 ≤ (gram (selectV V (pick i j))).permanent.re := by
  rw [←relabel _ enum4,h.table]
  change (1+‖outerP _ _ _‖)^2 ≤ _
  rw [outerP_expr]
  exact four_lower _ _ _ _

variable [Fintype I] [DecidableEq I] [Nonempty D]

theorem lieb_blocks [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (V : I × Bool → D → ℂ) (e : K ⊕ J ≃ I) :
    (gram (selectV V (e ∘ inl))).permanent.re *
      (gram (selectV V (e ∘ inr))).permanent.re ≤ (gram V).permanent.re :=
  lieb V ((sumProdDistrib K J Bool).symm.trans (prodCongr e (Equiv.refl Bool)))

end Modulus
