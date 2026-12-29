module
public import E.Adjusted

@[expose] public section
noncomputable section
namespace Expo.Data
open Real
variable {D : Data} {n s m b x y v a q : ℝ}

theorem fuse_short (r : Ready D) (z : Room D n) (sp : 1 ≤ s) (sm : s ≤ 3)
    (px : x ≤ D.left n m s b + 1/n)
    (py : y ≤ D.right n m s b) (pv : v ≤ D.next n m s b)
    (h : a ≤ (1-D.mist n)*(1-D.c*D.l*s)*x + D.mist n*y +
      (1-D.mist n)*(1-(1-D.c*D.l*s))*v+D.u) :
    a ≤ D.forecast n m s b := by
  have l : D.stayAt n s = 1-D.c*D.l*s := by
    rw [stayAt,stay,ite_eq_left (by linarith : s ≤ 1000)]
  rw [← l,← A,← Bstep] at h
  rw [forecast,transfer,fee,ite_eq_left sm,ite_eq_left sm]
  obtain ⟨g,u⟩ := A_range r z sp
  have np := z.np r
  have c := (show 0 ≤ 16/n by positivity).trans (B_range r z sp).1
  linarith only [h,mul_le_mul_of_nonneg_left px g,
    mul_le_mul_of_nonneg_left py (mist_range r z).1,mul_le_mul_of_nonneg_left pv c,
    mul_le_mul_of_nonneg_right u (one_div_pos.mpr np).le,r.tp,
    show 0 ≤ 48/n^2 by positivity]

theorem fuse_long (r : Ready D) (z : Room D n) (s4 : 4 ≤ s)
    (px : x ≤ D.left n m s b)
    (py : y ≤ D.right n m s b) (pv : v ≤ D.next n m s b)
    (pq : q ≤ 16/n*D.back n m s b + 48/n^2)
    (h : a ≤ D.A n s*x + D.mist n*y + (D.Bstep n s-16/n)*v+D.u+q+D.t) :
    a ≤ D.forecast n m s b := by
  have sp : 1 ≤ s := by linarith
  have o : ¬ s ≤ 3 := by linarith
  rw [forecast,transfer,fee,ite_eq_right o,ite_eq_right o]
  have c := sub_nonneg.mpr (B_range r z sp).1
  linarith only [h,pq,mul_le_mul_of_nonneg_left px (A_range r z sp).1,
    mul_le_mul_of_nonneg_left py (mist_range r z).1,mul_le_mul_of_nonneg_left pv c]
