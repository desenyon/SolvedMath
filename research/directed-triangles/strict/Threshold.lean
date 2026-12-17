import Improved

/-! Work over the integers. The off-diagonal entries of the threshold
matrix are 2 on arcs and -1 elsewhere, and its diagonal vanishes. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {x y : V}

open scoped Classical in
def coeff (r : V → V → Prop) (x y : V) : ℤ :=
  3 * mark r x y + (if x = y then 1 else 0) - 1

def evalRow (r : V → V → Prop) (w : V → ℤ) (x : V) : ℤ :=
  ∑ y, coeff r x y * w y

def Feasible (r : V → V → Prop) : Prop :=
  ∃ w : V → ℤ, (∀ v, 0 < w v) ∧ ∀ v, 0 < evalRow r w v

def Reflects (r : V → V → Prop) : Prop :=
  ∀ w : V → ℤ, (∀ x, 0 ≤ evalRow r w x) → ∀ x, 0 ≤ w x

abbrev rev (r : V → V → Prop) := fun x y => r y x

omit [Fintype V] in
theorem transpose (r : V → V → Prop) (x y : V) : coeff (rev r) x y = coeff r y x := by
  by_cases h : x = y
  · subst x; rfl
  simp [coeff,rev,mark,h,Ne.symm h]

omit [Fintype V] in
theorem diag (hr : IsOriented r) (x : V) : coeff r x x = 0 := by
  simp [coeff,mark,hr.loopless]

omit [Fintype V] in
theorem off (h : x ≠ y) : coeff r x y = 3 * mark r x y - 1 := by simp [coeff,h]

theorem formula (r : V → V → Prop) (w : V → ℤ) (x : V) :
    evalRow r w x = 3*(∑ y ∈ firstNeighbors r x, w y) + w x - ∑ y, w y := by
  classical
  simp only [evalRow,coeff,mark,sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    ← sum_filter]
  have k : univ.filter (r x) = firstNeighbors r x := by ext;simp
  rw [k]

theorem combine (r : V → V → Prop) (w u : V → ℤ) (a b : ℤ) (x : V) :
    evalRow r (fun y => a*w y + b*u y) x = a*evalRow r w x + b*evalRow r u x := by
  unfold evalRow
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem test (r : V → V → Prop) (z x : V) :
    evalRow r (atom z 1) x = coeff r x z := by
  classical
  simp [evalRow,atom,mul_ite]

theorem duality (r : V → V → Prop) (w p : V → ℤ) :
    ∑ x, p x * evalRow r w x = ∑ y, w y * evalRow (rev r) p y := by
  simp only [evalRow,transpose,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem uniform (ho : ∀ v, Fintype.card V ≤ 3*(firstNeighbors r v).card) :
    Feasible r := by
  refine ⟨fun _ => 1,fun _ => Int.zero_lt_one,?_⟩
  intro v
  rw [formula]
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ]
  have := ho v
  omega

end
end Triangle.Strict
