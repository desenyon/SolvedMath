module
public import E.Dist
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] [Fintype F]
abbrev CharF (G : Type) [AddCommGroup G] := AddChar G ℂ
def coef {G : Type} [AddCommGroup G] [Fintype G] (p : Dist G) (χ : CharF G) :=
  ∑ a, (p.wt a : ℂ) * χ a

def diff (p q : Dist F) : Dist F where
  wt x := avg q (fun y => p.wt (x+y))
  pos x := avg_nonneg _ fun _ => p.pos _
  total := by
    rw [← avg_sum q univ (fun y x => p.wt (x+y))]
    have h (y : F) : ∑ x, p.wt (x+y) = 1 :=
      (Equiv.sum_comp (Equiv.addRight y) p.wt).trans p.total
    simp only [h,avg_const]
