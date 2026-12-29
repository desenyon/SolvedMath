module
public import E.Conditional

@[expose] public section
noncomputable section
namespace Expo
open Finset Real Equiv
open scoped Classical
variable {n : ℕ}

def total {I : Type} [Fintype I] (w : I → ℝ) := ∑ i, w i
def sqWt {I : Type} [Fintype I] (w : I → ℝ) := ∑ i, (w i)^2

def lossMom {I : Type} (w : I → ℝ) (d : ℕ) (i j : I) :=
  if i=j then (0:ℝ) else (1/w i)^d+(1/w j)^d-(1/(w i+w j))^d

theorem reduce_sum (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) (g : ℝ → ℝ) :
    (∑ i, g (reduceWt e w i)) = ∑ i, g (w i) -
      (g (w (e 0)) + g (w (e (Fin.succ 0))) - g (w (e 0)+w (e (Fin.succ 0)))) := by
  have u := Equiv.sum_comp e (fun i => g (w i))
  rw [← u,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => g (w (e i))),
    Fin.sum_univ_succ (fun i => g (w (e i.succ)))]
  simp only [reduceWt,add_zero,add_succ]
  ring

theorem reduce_total (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) :
    total (reduceWt e w) = total w := by
  simpa [total] using reduce_sum w e (fun x => x)

theorem reduce_sq (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) :
    sqWt (reduceWt e w) = sqWt w + 2*w (e 0)*w (e (Fin.succ 0)) := by
  unfold sqWt
  rw [reduce_sum w e (fun x => x^2)]
  ring

theorem reduce_mom (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) (d : ℕ) :
    mom (reduceWt e w) d = mom w d - lossMom w d (e 0) (e (Fin.succ 0)) := by
  rw [lossMom,ite_eq_right (e.injective.ne (Fin.succ_ne_zero _).symm)]
  exact reduce_sum w e (fun x => (1/x)^d)

theorem drop_sum (w : Fin (n+3) → ℝ) (e : Perm (Fin (n+3))) (g : ℝ → ℝ) :
    (∑ i, g (dropWt e w i)) = ∑ i, g (w i) - g (w (e 0)) - g (w (e (Fin.succ 0))) -
      g (w (e (Fin.succ (Fin.succ 0)))) := by
  rw [← Equiv.sum_comp e (fun i => g (w i)),Fin.sum_univ_succ (fun i => g (w (e i))),
    Fin.sum_univ_succ (fun i => g (w (e i.succ))),Fin.sum_univ_succ (fun i => g (w (e i.succ.succ)))]
  unfold dropWt
  ring

theorem drop_mono (w : Fin (n+3) → ℝ) (e : Perm (Fin (n+3))) (g : ℝ → ℝ)
    (nn : ∀ x, 0 ≤ g x) : (∑ i, g (dropWt e w i)) ≤ ∑ i, g (w i) := by
  rw [drop_sum]
  exact (sub_le_self _ (nn _)).trans ((sub_le_self _ (nn _)).trans (sub_le_self _ (nn _)))

variable {I : Type} {w : I → ℝ}

theorem loss_mom_nn (h : ∀ i, 1 ≤ w i) (d : ℕ) (i j : I) :
    0 ≤ lossMom w d i j := by
  have a : 0 < w i := by linarith [h i]
  have b : 0 < w j := by linarith [h j]
  unfold lossMom
  split
  · exact le_rfl
  apply sub_nonneg.mpr
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le a (by linarith)) d) (by positivity)
