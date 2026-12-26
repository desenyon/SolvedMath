module
public import K.Marginals
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {s : ℝ}

def changeFactor (s : ℝ) (m : ℕ) : ℂ :=
  (diagonal (weight s m)).det * star (diagonal (weight s m)).det *
    (star (diagonal (pre s m)).det * (diagonal (pre s m)).det)

theorem uv (hs : 0 < s) : u s * v s = (2 + root s)⁻¹ := by
  have h := root_pos hs
  have hx : u s ^ 2 = (root s*(2+root s))⁻¹ := Real.sq_sqrt (by positivity)
  rw [v,show u s * (root s * u s) = root s * u s ^ 2 by ring,hx]
  field_simp

theorem cf_zero (hs : 0 < s) : changeFactor s 0 = ((2 + (root s:ℂ))^4)⁻¹ := by
  let d := (diagonal (weight s 0)).det
  have h : d * star d = ((2 + (root s : ℂ)) ^ 2)⁻¹ := by
    unfold d
    rw [det_diagonal,star_prod,←prod_mul_distrib]
    simp only [sq hs]
    have he : (u s:ℂ) * v s = (2 + (root s:ℂ))⁻¹ := by exact_mod_cast uv hs
    change ∏ i : J, (coord s i:ℂ) = _
    rw [←inv_pow,←he]
    norm_num [Fin.prod_univ_succ,coord,mark]
    ring
  change d * star d * (star d * d) = _
  rw [mul_comm (star d) d,h,←mul_inv]
  congr 1
  ring

theorem cf_step (hs : 0 < s) (m : ℕ) :
    changeFactor s (m+1) * (s:ℂ) = changeFactor s m := by
  have h : (diagonal (weight s (m+1))).det =
      (↑(Real.sqrt s)⁻¹:ℂ) * (diagonal (weight s m)).det := by
    simp only [det_diagonal]
    exact (Fin.prod_univ_succ (n:=4+m) (weight s (m+1))).trans (by simp [weight])
  have k : (diagonal (pre s (m+1))).det = (diagonal (pre s m)).det := by
    simp only [det_diagonal]
    exact (Fin.prod_univ_succ (n:=4+m) (pre s (m+1))).trans (by simp [pre])
  unfold changeFactor
  rw [h,k,star_mul]
  conv_rhs => rw [←one_mul ((diagonal (weight s m)).det * _ * _), ←cancel hs]
  ring

theorem cf (hs : 0 < s) (m : ℕ) :
    changeFactor s m * (s:ℂ)^m = ((2 + (root s:ℂ))^4)⁻¹ := by
  induction m with
  | zero => rw [pow_zero,mul_one,cf_zero hs]
  | succ m ih => rw [pow_succ',←mul_assoc,cf_step hs,ih]

def bracket (m : ℕ) (s : ℝ) : ℝ :=
  184 - 40*(m+1:ℝ)*s + 2*(m+1:ℝ)*(m+2:ℝ)*s^2

theorem gm (hs : 0 < s) (m : ℕ) :
    gamma (coeff (extMap s m)) =
      (m.factorial:ℂ) * bracket m s / (2+(root s:ℂ))^4 := by
  have hr : coeff (raw s m) = W (corner 0 m) (mask m) s := rfl
  rw [extMap,gm_comp,←mul_assoc,hr,lift_eval]
  change changeFactor s m * closed m 0 s = _
  unfold bracket closed constTerm linTerm topTerm
  rw [div_eq_mul_inv,←cf hs m]
  push_cast
  ring
end Shift
