module
public import P.SelectStep

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {n : ℕ} {H M : ℝ} {w : Fin n → ℝ}

def excess (H M : ℝ) (w : Fin n → ℝ) := max 0 (lightCount H w - M)
def medium (H w : ℝ) := w ≠ 1 ∧ w < H

theorem count_as_nat (f : Fin n → Prop) :
    ∃ j : ℕ, ∑ i, ind (f i) = (j:ℝ) := by
  refine ⟨(univ.filter f).card,?_⟩
  simp [ind,sum_boole]

theorem cap_gap {j : ℕ} (M : ℝ) (h : M = j) (w : Fin n → ℝ) (H : ℝ)
    (u : M < lightCount H w) : M+1 ≤ lightCount H w := by
  obtain ⟨k,g⟩ := count_as_nat (fun i => w i < H)
  unfold lightCount at *
  rw [g,h] at u ⊢
  exact_mod_cast (show j+1 ≤ k by exact_mod_cast u)

theorem light_mono {w : Fin (n+2) → ℝ} (h : ∀ i, 1 ≤ w i)
    (e : Perm (Fin (n+2))) (H : ℝ) :
    lightCount H (reduceWt e w) + ind (w (e 0)<H) ≤ lightCount H w := by
  have a := reduce_sum w e (fun x => ind (x<H))
  have y : ind (w (e 0)+w (e (Fin.succ 0))<H) ≤ ind (w (e (Fin.succ 0))<H) :=
    ind_mono (fun t => by linarith only [h (e 0),t])
  unfold lightCount
  linarith only [y,a]

theorem excess_mono {w : Fin (n+2) → ℝ} (h : ∀ i, 1 ≤ w i)
    (e : Perm (Fin (n+2))) (H M : ℝ) :
    excess H M (reduceWt e w) ≤ excess H M w :=
  max_le_max le_rfl (sub_le_sub_right (by
    linarith only [light_mono h e H,ind_nonneg (w (e 0)<H)]) _)

def lossRow (H M : ℝ) (w : Fin n → ℝ) (i : Fin n) :=
  ind (M < lightCount H w ∧ medium H (w i))

theorem loss_gain {w : Fin (n+2) → ℝ} (h : ∀ i, 1 ≤ w i) (j : ℕ) (m : M = j)
    (e : Perm (Fin (n+2))) :
    excess H M (reduceWt e w) + lossRow H M w (e 0) ≤ excess H M w := by
  rw [lossRow]
  by_cases y : M < lightCount H w ∧ medium H (w (e 0))
  · have a := light_mono h e H
    rw [yes y.2.2] at a
    rw [yes y,excess,excess,max_eq_right (sub_nonneg.mpr y.1.le),← le_sub_iff_add_le]
    apply max_le <;> linarith only [a,cap_gap M m w H y.1]
  rw [no y,_root_.add_zero]
  exact excess_mono h e _ _

theorem loss_sum (h : singles w ≤ M) (H : ℝ) :
    excess H M w ≤ ∑ i, lossRow H M w i := by
  by_cases e : M < lightCount H w
  · have q (i : Fin n) : ind (w i < H) ≤ ind (w i=1)+lossRow H M w i := by
      by_cases t : w i=1
      · rw [yes t]
        exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
      rw [no t,zero_add]
      exact ind_mono fun u => ⟨e,t,u⟩
    have y := sum_le_sum (s:=univ) fun i _ => q i
    rw [sum_add_distrib,← lightCount,← singles] at y
    rw [excess,max_eq_right (sub_nonneg.mpr e.le)]
    linarith
  rw [excess,max_eq_left (sub_nonpos.mpr (not_lt.mp e))]
  exact sum_nonneg fun i _ => ind_nonneg _
