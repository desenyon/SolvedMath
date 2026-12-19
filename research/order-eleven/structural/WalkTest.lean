import Positive

/-! Equality on the graph obtained by deleting x determines the
normalized weights modulo all powers of three by a walk recurrence.
The proof uses integer weights throughout. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V} {w : V → ℤ}

def traceStep (r : V → V → Prop) (x : V) : ℕ → V → ℤ
  | 0, _ => 0
  | n+1, i => 1 - 3 * ∑ j ∈ (firstNeighbors r i).erase x, traceStep r x n j

def walkTest (r : V → V → Prop) (x : V) (n : ℕ) :=
  ∑ i ∈ univ.erase x, traceStep r x n i

theorem Response.primitive (h : Response r x w) (zero : w x = 0) :
    ∃ z, Response r x z ∧ z x = 0 ∧ ¬ (3:ℤ) ∣ ∑ i, z i := by
  let P := fun n : ℕ => ∃ z, Response r x z ∧ z x = 0 ∧ (evalRow r z x).toNat = n
  have ex : ∃ n, P n := ⟨_,w,h,zero,rfl⟩
  obtain ⟨z,hz,zx,eq⟩ := Nat.find_spec ex
  refine ⟨z,hz,zx,?_⟩
  intro d
  let u := fun i => z i / 3
  have all (i) : z i = 3 * u i := by
    by_cases e : i = x
    · simp [u,e,zx]
    have row := hz.2.2 i e
    rw [formula] at row
    unfold u
    omega
  have div (i) : evalRow r z i = 3 * evalRow r u i := by
    conv => lhs; rw [show z = fun j => 3 * u j from funext all]
    exact scale _ _ _ _
  have hu : Response r x u := by
    refine ⟨fun i => ?_,?_,fun i ni => ?_⟩
    · have := hz.1 i
      have := all i
      omega
    · have := hz.2.1
      have := div x
      omega
    have := hz.2.2 i ni
    have := div i
    omega
  have ux : u x = 0 := by simp [u,zx]
  have m := Nat.find_min' ex (show P (evalRow r u x).toNat from ⟨u,hu,ux,rfl⟩)
  have := div x
  have := hu.2.1
  omega

theorem Response.walk_step (h : Response r x w) (zero : w x = 0) (n : ℕ) :
    ∀ i, i ≠ x → (3:ℤ)^n ∣ (∑ j, w j) * traceStep r x n i - w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i ne
    have e : ∑ j ∈ (firstNeighbors r i).erase x, w j = ∑ j ∈ firstNeighbors r i, w j :=
      sum_subset (erase_subset _ _) fun j hj k => by
        have u : j = x := by by_contra a;exact k (mem_erase.mpr ⟨a,hj⟩)
        rw [u,zero]
    have a := h.2.2 i ne
    rw [formula,← e] at a
    have d := dvd_sum (s := (firstNeighbors r i).erase x)
      (f := fun j => (∑ k, w k) * traceStep r x n j - w j)
      (fun j hj => ih j (mem_erase.mp hj).1)
    rw [sum_sub_distrib,← mul_sum] at d
    rw [pow_succ',traceStep]
    convert mul_dvd_mul_left (3:ℤ) (dvd_neg.mpr d) using 1
    linarith only [a]

private theorem cancel_three (n : ℕ) {a b : ℤ} (u : ¬ (3:ℤ) ∣ a) (d : (3:ℤ)^n ∣ a*b) :
    (3:ℤ)^n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at d ⊢
    have e : (3:ℤ) ∣ a*b := dvd_trans (dvd_mul_right _ _) d
    rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod] at e
    have v : (3:ℤ) ∣ b := by
      rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with h|h <;> rw [h] at e <;> omega
    obtain ⟨c,rfl⟩ := v
    rw [mul_left_comm] at d
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp d))

theorem Response.walk (h : Response r x w) (zero : w x = 0) (n : ℕ) :
    (3:ℤ)^n ∣ walkTest r x n - 1 := by
  obtain ⟨z,hz,zx,d⟩ := h.primitive zero
  have e := dvd_sum (s := univ.erase x)
    (f := fun j => (∑ k, z k) * traceStep r x n j - z j)
    (fun j hj => hz.walk_step zx n j (mem_erase.mp hj).1)
  rw [sum_sub_distrib,← mul_sum,sum_erase_eq_sub (f := z) (mem_univ x),zx,sub_zero] at e
  apply cancel_three n d
  rwa [walkTest,mul_sub,mul_one]

end
end Triangle.Strict
