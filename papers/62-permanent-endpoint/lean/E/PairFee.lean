module
public import E.Interior

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real Equiv
open scoped Classical
variable {D : Data} {I : Type} [Fintype I] {w : I → ℝ}

def pairFee (D : Data) (w : I → ℝ) (i j : I) :=
  D.massFee w + D.squareFee w + (2/(D.N^2*D.l))*w i*w j + D.scale*mergedLight w i j

theorem pair_diag (h : Interior D w) (r : Ready D) (i : I) : 0 ≤ D.pairFee w i i := by
  have q := light_nn w (size I-1) (by linarith [h.room.floor r])
  have a := mass_nn r h.toFits
  have b := square_nn r w
  have c := scale_pos r
  have d := r.lp
  have e : 0 < w i := by linarith [h.lower i]
  rw [pairFee,mergedLight,lossMom,ite_eq_left rfl,lossMom,ite_eq_left rfl,sub_zero,sub_zero]
  positivity

theorem pair_actual {n : ℕ} (w : Fin (n+2) → ℝ) (e : Perm (Fin (n+2))) :
    D.stock (reduceWt e w) = D.pairFee w (e 0) (e (Fin.succ 0)) := by
  simp only [stock,pairFee,massFee,squareFee,thinFee,mergedLight,reduce_total,reduce_sq,reduce_mom]
  have z : size (Fin (n+2)) - 1 = size (Fin (n+1)) := by simp [size];ring
  rw [z]
  ring

theorem pair_mean (D : Data) (w : I → ℝ) (p : Dist I) :
    blend p (D.pairFee w) = D.massFee w + D.squareFee w +
      2/(D.N^2*D.l) * avg p w * avg p w + D.scale*blend p (mergedLight w) := by
  unfold blend pairFee
  simp only [avg_add,avg_mul,avg_rmul,avg_const]

theorem uniform_pair [Nonempty I] (r : Ready D) (h : Interior D w) :
    blend (flat I) (D.pairFee w) ≤ D.stock w + 102*D.l/(D.l*size I)^2 := by
  have p := r.lp
  have q := r.Np
  have np := size_pos I
  have l := h.room.floor r
  have av : avg (flat I) w ≤ D.N/size I := by
    rw [flat_sum];exact div_le_div_of_nonneg_right h.sum np.le
  have ap : 0 ≤ avg (flat I) w := avg_nonneg _ (fun i => by linarith [h.lower i])
  have u : 2/(D.N^2*D.l)*avg (flat I) w*avg (flat I) w ≤ 2*D.l/(D.l*size I)^2 := by
    rw [mul_assoc,← pow_two]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap av 2)
      (by positivity : 0 ≤ 2/(D.N^2*D.l)))
    exact le_of_eq (by field_simp)
  have v := mul_le_mul_of_nonneg_left (thin_avg h.lower (by linarith)) (scale_pos r).le
  have z : 1/size I^2 ≤ D.l/(D.l*size I)^2 := by field_simp;linarith [r.small]
  rw [pair_mean,stock,thinFee]
  have j := h.light
  unfold thinFee at j
  simp only [div_eq_mul_inv] at *
  linarith only [u,v,z,mul_le_mul_of_nonneg_left j (inv_nonneg.mpr (sq_nonneg (size I)))]

theorem weighted_pair (r : Ready D) (h : Interior D w) :
    blend (h.bias r) (D.pairFee w) ≤ D.stock w + 28*D.l := by
  have p := r.lp
  have q := r.Np
  have np := h.room.np r
  have l := h.room.floor r
  have ap : 0 ≤ avg (h.bias r) w := avg_nonneg _ (fun i => by linarith [h.lower i])
  have u : 2/(D.N^2*D.l)*avg (h.bias r) w*avg (h.bias r) w ≤ 8*D.l := by
    rw [mul_assoc,← pow_two]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap (h.average r) 2)
      (by positivity : 0 ≤ 2/(D.N^2*D.l)))
    exact le_of_eq (by field_simp;ring)
  have v := mul_le_mul_of_nonneg_left (crude_avg h.lower (by linarith) (h.bias r)) (scale_pos r).le
  have z : 1/size I ≤ D.l := by rw [div_le_iff₀ np];linarith [h.room.lower r]
  rw [pair_mean,stock,thinFee]
  have j := h.light
  unfold thinFee at j
  simp only [div_eq_mul_inv] at *
  linarith only [u,v,z,mul_le_mul_of_nonneg_left j (inv_nonneg.mpr np.le)]
