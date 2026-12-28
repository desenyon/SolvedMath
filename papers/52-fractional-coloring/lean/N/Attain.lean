module
public import N.Weights
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Lift
open scoped Classical

def c : D → ℝ
  | none => 7 / 28
  | some _ => 1 / 28

def blocks (z : Seed × D) := base (star z.1) z.2
def w := weight blocks (fun z => c z.2)

theorem subtotal : ∑ d, c d = 13 / 28 := by
  norm_num [Fintype.sum_option,c]

theorem sum_w : ∑ S, w S = 13 / 7 := by
  unfold w
  rw [total,Fintype.sum_prod_type]
  simp only [subtotal]
  norm_num [Seed]

theorem by_seed (t : Pattern) (b : Bool) (i : Fin 3) (s : Bool) :
    (∑ d, if some (b,i,s) ∈ base t d then c d else 0) =
      if s = t i then 13 / 28 else 1 / 28 := by
  by_cases h : s = t i
  · simpa [base,h] using subtotal
  simp [base,h,c]

theorem balance (i : Fin 3) (s : Bool) :
    (∑ a : Seed, if s = star a i then (13 : ℝ) / 28 else 1 / 28) = 1 := by
  rw [Fintype.sum_prod_type]
  fin_cases i <;> cases s <;> norm_num [star]

theorem exact_w (x : E) : (∑ S, if x ∈ S then w S else 0) = 1 := by
  unfold w
  rw [count,Fintype.sum_prod_type]
  unfold blocks
  rcases x with _ | ⟨b,i,s⟩
  · norm_num [base,c,Seed]
  simp_rw [by_seed]
  exact balance i s

theorem feasible : valid (mat false) (mat true) w := by
  refine ⟨?_,?_,fun x => (exact_w x).ge⟩
  · intro S
    unfold w weight
    apply Finset.sum_nonneg
    rintro ⟨a,d⟩ _
    split
    · cases d <;> norm_num [c]
    exact le_rfl
  intro S h
  obtain ⟨⟨a,d⟩,rfl⟩ := supported blocks (fun z => c z.2) S h
  exact ⟨selected false _ (even_star a) d,selected true _ (even_star a) d⟩
