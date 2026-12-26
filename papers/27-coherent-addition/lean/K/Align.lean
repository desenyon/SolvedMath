module
public import K.Hered
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder

variable {n : ℕ}

def axis (n : ℕ) : Fin (n+1) → ℂ := Pi.single 0 1

theorem align (v : Fin (n+1) → ℂ) (h : v ≠ 0) :
    ∃ M : Sq (n+1), M.det ≠ 0 ∧ M *ᵥ v = axis n := by
  obtain ⟨k,hk⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp h
  let p := swap (0 : Fin (n+1)) k
  let M : Sq (n+1) := of fun i j =>
    (if p i = j then 1 else 0) + (axis n i - v (p i)) * (v k)⁻¹ * (if k = j then 1 else 0)
  have act (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
      (M *ᵥ z) i = z (p i) + (axis n i - v (p i)) * (v k)⁻¹ * z k := by
    simp [M,mulVec,dotProduct,add_mul,sum_add_distrib]
  refine ⟨M,?_,?_⟩
  · apply isUnit_iff_ne_zero.mp
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_injective_iff_isUnit.mp
    intro x y e
    have t := congrFun e 0
    rw [act,act,show p 0 = k by simp [p],show axis n 0 = 1 by simp [axis]] at t
    have he : x k = y k := by
      field_simp at t
      linear_combination t
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    have a := congrFun e j
    rw [act,act,he] at a
    exact add_right_cancel a
  · ext i
    rw [act,mul_assoc,inv_mul_cancel₀ hk]
    ring
end Slice
