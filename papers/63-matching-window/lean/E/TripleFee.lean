module
public import E.PairFee

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv
open scoped Classical
variable {D : Data} {n : ℕ}

theorem Fits.merge {w : Fin (n+2) → ℝ} (h : Fits D w)
    (e : Perm (Fin (n+2))) : Fits D (reduceWt e w) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [reduceWt,add_zero]
      linarith [h.lower (e 0),h.lower (e (Fin.succ 0))]
    | succ i => rw [reduceWt,add_succ];exact h.lower _
  rw [reduce_total]
  exact h.sum

variable {w : Fin (n+3) → ℝ}

theorem drop_total (w : Fin (n+3) → ℝ) (e : Perm (Fin (n+3))) :
    total (dropWt e w) = total w - w (e 0) - w (e (Fin.succ 0)) -
      w (e (Fin.succ (Fin.succ 0))) := drop_sum w e (fun i => i)

theorem Fits.drop (h : Fits D w) (e : Perm (Fin (n+3))) : Fits D (dropWt e w) := by
  refine ⟨fun i => h.lower _,?_⟩
  rw [drop_total]
  linarith only [h.sum,h.lower (e 0),h.lower (e (Fin.succ 0)),h.lower (e (Fin.succ (Fin.succ 0)))]

theorem triple_fee (r : Ready D) (h : Interior D w) (e : Perm (Fin (n+3))) :
    D.stock (dropWt e w) ≤ D.stock w + 21/(D.l*size (Fin (n+3))) := by
  let m := size (Fin (n+3))
  have p := r.lp
  have np := h.room.np r
  have q : 0 < m := np
  have sn : m = (n:ℝ)+3 := by simp [m,size]
  have z : D.massFee (dropWt e w) ≤ D.massFee w + 1/(D.l*m) := by
    rw [massFee,massFee,drop_total]
    have a : 3*D.l*D.B ≤ 1/(D.l*m) := by
      rw [le_div_iff₀ (mul_pos p q)]
      exact le_trans (mul_le_mul_of_nonneg_left (h.room.upper r)
        (by have := r.Bp;positivity)) r.charge
    linarith only [a,mul_le_mul_of_nonneg_left (h.max r (e 0)) p.le,
      mul_le_mul_of_nonneg_left (h.max r (e (Fin.succ 0))) p.le,
      mul_le_mul_of_nonneg_left (h.max r (e (Fin.succ (Fin.succ 0)))) p.le]
  have b : D.squareFee (dropWt e w) ≤ D.squareFee w :=
    div_le_div_of_nonneg_right (drop_mono w e (fun i => i^2) (fun _ => sq_nonneg _))
      (mul_nonneg (sq_nonneg _) p.le)
  have x : D.thinFee (dropWt e w) ≤ D.thinFee w + 20/(D.l*m) := by
    have g : 100 ≤ m := by have := h.room.floor r; unfold m;linarith
    have k := thin_drop w e (show 100 ≤ (n:ℝ)+3 by linarith)
    rw [← sn] at k
    have s := mul_le_mul_of_nonneg_left k (scale_pos r).le
    have y : D.thinFee (dropWt e w) ≤ (1+20/m)*D.thinFee w := by
      rw [thinFee,thinFee,show size (Fin n) = (n:ℝ) by simp [size],mul_left_comm]
      exact s
    have f : 20/m ≤ 20/(D.l*m) := by
      gcongr
      exact mul_le_of_le_one_left q.le (by linarith [r.small])
    linarith only [y,f,mul_le_mul_of_nonneg_left h.light (show 0 ≤ 20/m by positivity)]
  change D.stock (dropWt e w) ≤ D.stock w + 21/(D.l*m)
  unfold stock
  simp only [div_eq_mul_inv] at z x ⊢
  linarith only [z,x,b]
