module
public import E.Transform

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical

variable {F G I : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Fintype G]
    [Fintype I] [DecidableEq I]

def pull (χ : CharF G) (v : G) : CharF F :=
  χ.compAddMonoidHom ⟨⟨fun a => a • v,zero_smul _ _⟩,fun a b => add_smul a b v⟩

def lin (v : I → G) (x : I → F) := ∑ i, x i • v i

omit [Fintype G] [Fintype F] [DecidableEq I] in
theorem lin_char (v : I → G) (x : I → F) (χ : CharF G) :
    χ (lin v x) = ∏ i, pull χ (v i) (x i) := by
  unfold lin
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,χ.map_zero_eq_one]
  | @insert i s h ih =>
    rw [sum_insert h,prod_insert h,χ.map_add_eq_mul,ih]
    rfl

def probe (p : I → Dist F) (v : I → G) (z : G) (χ : CharF G) :=
  avg (joint p) fun x => (χ (lin v x - z)).re

theorem probe_sum (p : I → Dist F) (v : I → G) (z : G) :
    ∑ χ, probe p v z χ = size G * pr (joint p) (fun x => lin v x = z) := by
  unfold probe
  rw [pr,← avg_mul,← avg_sum (joint p) univ (fun x (χ : CharF G) => (χ (lin v x - z)).re)]
  simp only [orth,sub_eq_zero]

omit [Fintype G] in
theorem probe_zero (p : I → Dist F) (v : I → G) (z : G) : probe p v z 0 = 1 := by
  simp [probe,AddChar.zero_apply]

theorem probe_norm (p : I → Dist F) (v : I → G) (z : G) (χ : CharF G) :
    |probe p v z χ| ≤ ∏ i, ‖coef (p i) (pull χ (v i))‖ := by
  have e : probe p v z χ = ((∏ i, coef (p i) (pull χ (v i))) * χ (-z)).re := by
    rw [probe,avg]
    simp only [coef,Fintype.prod_sum (κ:=fun _ : I => F)
      (fun i a => ((p i).wt a : ℂ) * pull χ (v i) a),Finset.sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib,← lin_char,← Complex.ofReal_prod,mul_assoc,← χ.map_add_eq_mul]
    simp only [joint,sub_eq_add_neg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,neg_zero,_root_.add_zero]
  rw [e]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,χ.norm_apply,mul_one,norm_prod]
