module
public import K.Lift
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {s : ℝ}

def root (s : ℝ) := Real.sqrt (1+s)
def u (s : ℝ) := Real.sqrt ((root s*(2+root s))⁻¹)
def v (s : ℝ) := root s * u s
def coord (s : ℝ) (i : J) := if mark i = 1 then u s else v s

def weight (s : ℝ) : (m : ℕ) → Fin (4+m) → ℂ
  | 0 => fun i => ↑(Real.sqrt (coord s i))
  | m+1 => Fin.cons (↑(Real.sqrt s)⁻¹) (weight s m)
def pre (s : ℝ) : (m : ℕ) → Fin (4+m) → ℂ
  | 0 => weight s 0
  | m+1 => plus (pre s m)

theorem root_pos (hs : 0 < s) : 0 < root s := by unfold root; positivity
theorem u_pos (hs : 0 < s) : 0 < u s := by
  have := root_pos hs
  unfold u
  positivity
theorem v_pos (hs : 0 < s) : 0 < v s := by
  have := root_pos hs
  unfold v u
  positivity

theorem sq (hs : 0 < s) (i : J) :
    weight s 0 i * star (weight s 0 i) = (coord s i:ℂ) := by
  have hh : 0 ≤ coord s i := by unfold coord; split; exact (u_pos hs).le; exact (v_pos hs).le
  simp [weight,←Complex.ofReal_mul,Real.mul_self_sqrt hh]

theorem equations (hs : 0 < s) :
    u s * ((1+s)*u s + 2*v s) = 1 ∧ v s*(v s+2*u s) = 1 := by
  have h := root_pos hs
  have he : 1+s = root s ^ 2 := (Real.sq_sqrt (by linarith : 0 ≤ 1+s)).symm
  unfold v
  rw [he]
  have hx : u s ^ 2 = (root s*(2+root s))⁻¹ := Real.sq_sqrt (by positivity)
  have hv : (root s*(2+root s)) * u s ^ 2 = 1 := by rw [hx,mul_inv_cancel₀ (by positivity)]
  constructor <;> linear_combination hv

def raw (s : ℂ) (m : ℕ) := corner 0 m + s • op (mask m)
def extMap (s : ℝ) (m : ℕ) : Hom (4+m) :=
  compMap (raw s m) (diagonal (weight s m)) (diagonal (pre s m))

theorem raw_pos (hs : 0 ≤ s) (m : ℕ) : Positive (raw s m) := by
  intro X h
  exact (corner_pos le_rfl m X h).add
    ((h.mul_mul_conjTranspose_same _).smul (show (0:ℂ) ≤ s by exact_mod_cast hs))

theorem raw_entry (s : ℂ) (m : ℕ) (a b i j : Fin (4+m)) :
    coeff (raw s m) a b i j = coeff (corner 0 m) a b i j +
      s * (if i=a ∧ j=b then mask m a * star (mask m b) else 0) := by
  rw [←op_entry]
  rfl

theorem scaled_entry (s : ℝ) (m : ℕ) (a b i j : Fin (4+m)) :
    coeff (extMap s m) a b i j =
      (weight s m i * star (weight s m j)) * (star (pre s m a) * pre s m b) *
        coeff (raw s m) a b i j := by
  rw [extMap,comp_coef]
  simp [bars,diagonal_apply,ite_mul]
  ring

theorem tail_entry (s : ℝ) (m : ℕ) (a b i j : Fin (4+m)) :
    coeff (extMap s (m+1)) a.succ b.succ i.succ j.succ = coeff (extMap s m) a b i j := by
  simp [scaled_entry,weight,pre,raw_entry,corner,mask]

theorem cancel (hs : 0 < s) :
    (↑(Real.sqrt s)⁻¹ : ℂ) * s * star (↑(Real.sqrt s)⁻¹ : ℂ) = 1 := by
  have h := Real.sq_sqrt hs.le
  have hc : (Real.sqrt s : ℂ) ^ 2 = s := by exact_mod_cast h
  have hn : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_inv]
  field_simp
  exact hc.symm

theorem diag_head (hs : 0 < s) (m : ℕ) (i j : Fin (4+(m+1))) :
    coeff (extMap s (m+1)) 0 0 i j = if i=0 ∧ j=0 then 1 else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [scaled_entry,raw_entry,corner,hi,hj,weight,pre,mask]
  simpa [mul_assoc,mul_left_comm,mul_comm] using cancel hs

theorem diag_input (hs : 0 < s) (m : ℕ) (a b : Fin (4+(m+1))) :
    coeff (extMap s (m+1)) a b 0 0 = if a=0 ∧ b=0 then 1 else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [scaled_entry,raw_entry,corner,ha,hb,weight,pre,mask,eq_comm]
  simpa [mul_assoc,mul_left_comm,mul_comm] using (cancel hs).symm
end Shift
