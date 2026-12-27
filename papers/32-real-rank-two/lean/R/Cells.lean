module
public import R.Weights
@[expose] public section
noncomputable section
namespace Plane
open Finset
def corr (near : Bool) (k : ℕ) : ℝ :=
  if near then hc k else if k = 3 then -2 else if k = 2 then -4/25 else 0

def diag (e u : ℕ) : ℝ := sharp * fac (2*u+e+1)
def off (e u v : ℕ) : ℝ := if u = v then (if 2*u+e = 0 then 0 else -fac (2*u+e))
  else (↑(u-v+(v-u):ℕ):ℝ)*fac (u+v+e-1)
def defect (near : Bool) (e : ℕ) : K := fun u v =>
  off e u v - (-1:ℝ)^e*corr near (u+v+e)
def coeff (near : Bool) (e : ℕ) : K := fun u v =>
  defect near e u v + if u=v then diag e u else 0
def edge (e u : ℕ) : ℝ := 2*wt u*(maxRow (u+e) - ∑ z ∈ range 40, entry (u+e) z)
def core (near : Bool) (e : ℕ) : K := fun u v =>
  if near && e == 0 && (u == 0 || v == 0) then 0 else
    coeff near e u v*wt u*wt v - if u=v then edge e u else 0

theorem penalty_eq (e u : ℕ) (hu : u < 40) : (penalty e u:ℝ) = d * edge e u := by
  unfold edge maxRow penalty
  rw [wt_eq hu]
  push_cast
  rw [isum_eq]
  have h : ∑ j ∈ range 40, ((sf (u+j+e)*w j:ℤ):ℝ) = ∑ z ∈ range 40, entry (u+e) z := by
    refine sum_congr rfl fun j hj => ?_
    rw [entry,wt_eq (mem_range.mp hj),show u+e+j=u+j+e by omega,fac,sf_eq]
    push_cast
    rfl
  rw [h,sf_eq,fac]
  ring

def mix (a b : ℝ) := ((lo:ℝ)+1-d*sharp)*a + (d*sharp-(lo:ℝ))*b

theorem corr_eq (near : Bool) (k : ℕ) :
    mix (hval near k lo) (hval near k (lo+1)) = d*corr near k := by
  cases near
  · by_cases h : k = 3
    · norm_num [mix,hval,corr,h,d]; ring
    · by_cases h' : k = 2 <;> norm_num [mix,hval,corr,h,h',d]; ring
  · simp only [mix,hval,corr,hc,ite_true]
    push_cast
    ring

theorem cell_real (near : Bool) (e u v : ℕ) (hu : u < 40) (hv : v < 40)
    (t : ℤ) (h : (near && e == 0 && (u == 0 || v == 0)) = false) :
    (cell near e u v t : ℝ) =
      (off e u v*d - (-1:ℝ)^e*hval near (u+v+e) t)*wt u*wt v +
      if u = v then fac (2*u+e+1)*t*wt u*wt u - d*edge e u else 0 := by
  simp only [cell,h,Bool.false_eq_true,ite_false,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_pow,Int.cast_neg,Int.cast_one,apply_ite Int.cast,Int.cast_zero,
    Int.cast_natCast,penalty_eq e u hu,wt_eq hu,wt_eq hv]
  simp [off,fac,sf_eq]

theorem blend_eq (near : Bool) (e u v : ℕ) (hu : u < 40) (hv : v < 40) :
    blend near e u v = d*core near e u v := by
  cases h : near && e == 0 && (u == 0 || v == 0)
  · have r := corr_eq near (u+v+e)
    unfold mix at r
    simp only [blend,endpoint,cell_real near e u v hu hv _ h,core,h,Bool.false_eq_true,
      ite_false,coeff,defect,diag]
    by_cases a : u = v
    · subst v
      simp only [ite_true]
      push_cast at r ⊢
      linear_combination -(-1:ℝ)^e*wt u*wt u*r
    · simp only [a,ite_false]
      linear_combination -(-1:ℝ)^e*wt u*wt v*r
  · simp [core,blend,endpoint,cell,h]

theorem core_pos (near : Bool) {e : ℕ} (he : e ≤ 1) (x : ℕ → ℝ) :
    0 ≤ qform (range 40) (core near e) x := by
  have a := blend_pos near he x
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by norm_num [d])
  rw [mul_zero,←qscale]
  refine a.trans_eq (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
  rw [blend_eq near e i j (mem_range.mp hi) (mem_range.mp hj)]
end Plane
