module
public import E.Dist
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

structure Mix (F : Type) where
  t : ℝ
  pos : 0 < t
  small : t ≤ 1

variable {F : Type} [Field F] [Fintype F] (M : Mix F)

def Mix.rho := 1 - M.t
omit [Field F] [Fintype F] in
theorem Mix.rho_nn : 0 ≤ M.rho := sub_nonneg.mpr M.small
omit [Field F] [Fintype F] in
theorem Mix.rho_lt : M.rho < 1 := sub_lt_self _ M.pos

abbrev CharF (G : Type) [AddCommGroup G] := AddChar G ℂ
def coef {G : Type} [AddCommGroup G] [Fintype G] (p : Dist G) (χ : CharF G) :=
  ∑ a, (p.wt a : ℂ) * χ a

def Allowed (p : Dist F) :=
  (∀ a, p.wt a ≤ M.rho) ∧ (∀ χ : CharF F, χ ≠ 0 → ‖coef p χ‖ ≤ M.rho)

theorem atom_le {p : Dist F} (hp : Allowed M p) (a : F) : p.wt a ≤ M.rho := hp.1 a

def diff (p q : Dist F) : Dist F where
  wt x := avg q (fun y => p.wt (x+y))
  pos x := avg_nonneg _ fun _ => p.pos _
  total := by
    rw [← avg_sum q univ (fun y x => p.wt (x+y))]
    have h (y : F) : ∑ x, p.wt (x+y) = 1 :=
      (Equiv.sum_comp (Equiv.addRight y) p.wt).trans p.total
    simp only [h,avg_const]

theorem diff_allowed {p : Dist F} (hp : Allowed M p) (q : Dist F) : Allowed M (diff p q) := by
  refine ⟨fun a => avg_bound q (fun x => hp.1 _),?_⟩
  intro χ hχ
  have e (y : F) : ∑ x, (p.wt (x+y) : ℂ) * χ x = coef p χ * χ (-y) := by
    rw [coef,Finset.sum_mul]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight y)]
    apply sum_congr rfl
    intro a _
    simp [mul_assoc,← AddChar.map_add_eq_mul]
  have d : coef (diff p q) χ = ∑ y, (q.wt y : ℂ) * (coef p χ * χ (-y)) := by
    conv_lhs => simp only [coef,diff,avg,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← e,mul_sum]
    simp only [mul_assoc]
  rw [d]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (avg_const q M.rho).le
  apply sum_le_sum
  intro y _
  rw [norm_mul,norm_mul,χ.norm_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q.pos _),
    mul_one]
  exact mul_le_mul_of_nonneg_left (hp.2 _ hχ) (q.pos y)
