module
public import Range.Weights
@[expose] public section
namespace SignRange

theorem fac_growth (h q : ℕ) (h1 : 8≤q) (h2 : h≤2*q) :
    32*h*fac (q-4) ≤ fac q := by
  have hq : 4*4*4 ≤ ((q:ℤ)-1)*(q-2)*(q-3) := by
    have hn : 0≤((q:ℤ)-1)*(q-2) := mul_nonneg (by omega) (by omega)
    gcongr <;> omega
  have hm := fac_pos (q-4)
  have h3 : 32*h ≤ (q:ℤ)*((q-1)*(q-2)*(q-3)) := by
    have h4 := mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg q)
    omega
  apply le_trans (mul_le_mul_of_nonneg_right h3 hm.le)
  rw [fac_step q (by omega),fac_step (q-1) (by omega),show q-1-1=q-2 by omega,fac_step (q-2) (by omega),
    show q-2-1=q-3 by omega,fac_step (q-3) (by omega),show q-3-1=q-4 by omega]
  rw [Int.natCast_sub (by omega),Int.natCast_sub (by omega),Int.natCast_sub (by omega)]
  push_cast
  exact le_of_eq (by ring)

theorem weight_pos {L h j : ℕ} (hh : 10*L+20≤h) (hj : 2*j+2≤L) :
    0 < weight L h j := by
  have e := (rook_est (2*L-4*j-3) (h-(2*j+1)) (by omega)).2.2
  have ep := fac_pos (h-(2*j+1))
  exact mul_pos (by positivity) (by omega)

theorem weight_step {L h j : ℕ} (hh : 10*L+20≤h) (hj : 2*(j+2)+2≤L) :
    h * weight L h (j+2) ≤ weight L h j := by
  let q := h-(2*j+1)
  let a := 2*L-4*j-3
  let b := 2*L-4*(j+2)-3
  have e := (rook_est a q (by unfold q a; omega)).2.2
  have g := (rook_est b (q-4) (by unfold q b; omega)).2.1
  have ef := fac_growth h q (by unfold q; omega) (by unfold q; omega)
  have gt : (16:ℤ)*h*rook b fac (q-4) ≤ rook a fac q := by
    linarith [mul_le_mul_of_nonneg_left g (Int.natCast_nonneg h)]
  rw [weight,weight,show h-(2*(j+2)+1)=q-4 by unfold q; omega,
    show 2*(j+2)+1=2*j+1+4 by omega,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left gt (by positivity : (0:ℤ)≤2^(2*j+1)))
  unfold b
  exact le_of_eq (by ring)

end SignRange
