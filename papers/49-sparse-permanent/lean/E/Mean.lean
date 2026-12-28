module
public import E.Base

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {X : Type}

def size (X : Type) [Fintype X] : ℝ := Fintype.card X

theorem size_pos (X : Type) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size
  exact_mod_cast Fintype.card_pos (α:=X)


def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem yes {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
@[simp] theorem no {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind,h]
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases p : P
  · rw [yes p,yes (h p)]
  rw [no p]
  exact ind_nonneg _
