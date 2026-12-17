import Descent.Relative
import Mathlib.Tactic.Ring

/-! Clear one vanishing condition at a time, keeping the coefficient
on the new dependence positive. Signed old coefficients are permitted. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

def Combines (F : (V → ℤ) → ℤ) : Prop :=
  ∀ (u v : V → ℤ) (a b : ℤ),
    F ((fun x => a*u x) + fun x => b*v x) = a*F u + b*F v

theorem lift_zero (Z : Finset V) (F : (V → ℤ) → ℤ) (lin : Combines F)
    (zero : ∀ w, Vanishes r Z w → F w = 0) :
    ∃ n : ℤ, 0 < n ∧ ∃ p : V → ℤ, ∀ w, n * F w = ∑ u ∈ Z, p u * score r u w := by
  classical
  induction Z using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨1,by decide,fun _ => 0,fun w => by simp [zero w (by simp [Vanishes])]⟩
  | @insert x Z hx ih =>
    have ext (G : (V → ℤ) → ℤ) (hl : Combines G)
        (hz : ∀ w, Vanishes r Z w → G w = 0) (b c : ℤ) (hb : 0 < b)
        (eg : ∀ w, G w = b*F w - c*score r x w) :
        ∃ n : ℤ, 0 < n ∧ ∃ p : V → ℤ, ∀ w,
          n * F w = ∑ u ∈ insert x Z, p u * score r u w := by
      obtain ⟨m,hm,q,hq⟩ := ih G hl hz
      refine ⟨m*b,mul_pos hm hb,fun u => if u = x then m*c else q u,?_⟩
      intro w
      simp only [sum_insert hx,ite_true]
      rw [sum_congr (s₁ := Z) rfl (g := fun u => q u * score r u w)
        (fun u hu => by rw [ite_eq_right (show u ≠ x by rintro rfl;exact hx hu)]),← hq,eg]
      ring
    by_cases e : ∃ v, Vanishes r Z v ∧ 0 < score r x v
    · obtain ⟨v,hv,he⟩ := e
      let G := fun w => score r x v * F w - F v * score r x w
      refine ext G ?_ ?_ _ _ he (fun _ => rfl)
      · intro u w a b
        unfold G
        rw [lin,score_add,score_scale,score_scale]
        ring
      intro w hw
      let z := (fun i => score r x v * w i) + fun i => -score r x w * v i
      have hz : Vanishes r (insert x Z) z := by
        intro i hi
        unfold z
        rw [score_add,score_scale,score_scale]
        rcases mem_insert.mp hi with rfl|hi
        · ring
        rw [hw i hi,hv i hi,mul_zero,mul_zero,add_zero]
      have eq := zero z hz
      unfold z at eq
      rw [lin] at eq
      unfold G
      rw [← eq]
      ring
    refine ext F lin ?_ 1 0 (by decide) (fun w => by ring)
    intro w hw
    apply zero
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have k := not_exists.mp e w
      have k' := not_exists.mp e (fun i => -1 * w i)
      have hv : Vanishes r Z (fun i => -1 * w i) := by
        intro i hi
        rw [score_scale,hw i hi,mul_zero]
      rw [score_scale] at k'
      have h₁ := not_lt.mp (fun a => k ⟨hw,a⟩)
      have h₂ := not_lt.mp (fun a => k' ⟨hv,a⟩)
      omega
    exact hw i hi

end
end Triangle
