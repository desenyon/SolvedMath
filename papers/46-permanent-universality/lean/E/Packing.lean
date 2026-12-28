module
public import E.Features

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {X Y : Type} [Fintype X] (p : Dist X) (g : X → Y) (S : Finset Y)

theorem sum_mass : ∑ s ∈ S, mass p g s = pr p (fun x => g x ∈ S) := by
  unfold mass pr
  rw [← avg_sum p S (fun x s => ind (g x = s))]
  apply avg_eq
  intro x
  by_cases h : g x ∈ S <;> simp [ind,h]

variable [AddCommGroup Y]

def Stable (e : ℝ) := ∀ s ∈ S, ∀ z : Y, |mass p g (z+s) - mass p g z| ≤ e

theorem packing (u v : Y)
    (avoid : ∀ z : Y, z ∈ S → z+u ∈ S → z+v ∈ S → z+u+v ∈ S → False) :
    pr p (fun x => g x ∈ S) + pr p (fun x => g x + u ∈ S) +
      pr p (fun x => g x + v ∈ S) + pr p (fun x => g x + u + v ∈ S) ≤ 3 := by
  unfold pr
  rw [← avg_add,← avg_add,← avg_add]
  apply avg_bound
  intro x
  have h := avoid (g x)
  unfold ind
  split_ifs <;> norm_num
  apply h <;> assumption

variable {p g S} {e : ℝ}
theorem Stable.lower (h : Stable p g S e) (u : Y) :
    (S.card : ℝ) * (mass p g 0 - e) ≤ pr p (fun x => g x + u ∈ S) +
      (S.card : ℝ) * (mass p g 0 - mass p g (-u)) := by
  rw [← sum_mass,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have t : mass p (fun x => g x + u) s = mass p g (-u+s) := by
    apply pr_eq
    intro x
    change g x + u = s ↔ g x = -u+s
    rw [add_comm (g x),eq_neg_add_iff_add_eq]
  rw [t]
  linarith [(abs_le.mp (h s hs (-u))).1]

theorem Stable.direct (h : Stable p g S e) :
    (S.card : ℝ) * (mass p g 0 - e) ≤ pr p (fun x => g x ∈ S) := by
  simpa using h.lower 0

theorem Stable.pack (h : Stable p g S e) (he : 0 < e) {u v : Y} (hu : u ∈ S) (hv : v ∈ S)
    (avoid : ∀ z : Y, z ∈ S → z+u ∈ S → z+v ∈ S → z+u+v ∈ S → False) :
    (S.card : ℝ) * (mass p g 0 - 3*e) ≤ 3/4 := by
  have a := (abs_le.mp (h u hu (-u))).2
  have b := (abs_le.mp (h v hv (-v))).2
  have c := (abs_le.mp (h v hv (-(u+v)))).2
  rw [neg_add_cancel] at a b
  rw [neg_add,add_assoc,neg_add_cancel,_root_.add_zero] at c
  have d := packing p g S u v avoid
  simp only [add_assoc] at d
  have n : 0 ≤ (S.card : ℝ) := by positivity
  linarith [h.direct,h.lower u,h.lower v,h.lower (u+v),
    mul_le_mul_of_nonneg_left a n,mul_le_mul_of_nonneg_left b n,
    mul_le_mul_of_nonneg_left (show mass p g 0 - mass p g (-(u+v)) ≤ 2*e by rw [neg_add];linarith) n,
    mul_nonneg n he.le]
