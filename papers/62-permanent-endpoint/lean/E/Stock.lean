module
public import E.Shape

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real
open scoped Classical
variable {D : Data} {I : Type} [Fintype I] {w : I → ℝ}

def scale (D : Data) := 10^16*D.N/D.R
def massFee (D : Data) (w : I → ℝ) := D.l*(D.N-total w)
def squareFee (D : Data) (w : I → ℝ) := sqWt w/(D.N^2*D.l)
def thinFee (D : Data) (w : I → ℝ) :=
  D.scale * thin (size I) (mom w 2) (mom w 4)
def stock (D : Data) (w : I → ℝ) := D.massFee w + D.squareFee w + D.thinFee w

structure Fits (D : Data) (w : I → ℝ) : Prop where
  lower : ∀ i, 1 ≤ w i
  sum : total w ≤ D.N

structure Interior (D : Data) (w : I → ℝ) : Prop extends Fits D w where
  room : D.Room (size I)
  light : D.thinFee w ≤ 1
  square : D.squareFee w ≤ 1
  heavy : D.massFee w ≤ 1

theorem scale_pos (r : Ready D) : 0 < D.scale :=
  div_pos (mul_pos (by norm_num) r.Np) r.Rp

theorem mass_nn (r : Ready D) (h : Fits D w) : 0 ≤ D.massFee w :=
  mul_nonneg r.lp.le (sub_nonneg.mpr h.sum)

theorem square_nn (r : Ready D) (w : I → ℝ) : 0 ≤ D.squareFee w :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) r.lp.le)

theorem thin_nn (r : Ready D) (w : I → ℝ) : 0 ≤ D.thinFee w :=
  mul_nonneg (scale_pos r).le (light_nn _ _ (Nat.cast_nonneg _))

theorem stock_nn (r : Ready D) (h : Fits D w) : 0 ≤ D.stock w :=
  add_nonneg (add_nonneg (mass_nn r h) (square_nn r w)) (thin_nn r w)

theorem stock_interior (r : Ready D) (h : Fits D w)
    (z : D.Room (size I)) (u : D.stock w ≤ 1) : Interior D w := by
  rw [stock] at u
  have a := mass_nn r h
  have b := square_nn r w
  have c := thin_nn r w
  exact ⟨h,z,by linarith,by linarith,by linarith⟩

theorem Interior.square_le (h : Interior D w) (r : Ready D) :
    sqWt w ≤ D.N^2*D.l := by
  have q := h.square
  rw [squareFee,div_le_iff₀ (mul_pos (sq_pos_of_pos r.Np) r.lp),one_mul] at q
  exact q

theorem Interior.max (h : Interior D w) (r : Ready D) (i : I) : w i ≤ D.B := by
  have q : (w i)^2 ≤ sqWt w :=
    single_le_sum (f:=fun j => (w j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact le_of_sq_le_sq (q.trans ((h.square_le r).trans r.maxsq)) r.Bp.le

theorem Interior.half (h : Interior D w) (r : Ready D) : D.N/2 ≤ total w := by
  have g := h.heavy
  rw [massFee] at g
  apply le_of_mul_le_mul_left _ r.lp
  linarith only [r.eq,g,r.big,r.top]

theorem Interior.total_pos (h : Interior D w) (r : Ready D) : 0 < total w :=
  (half_pos r.Np).trans_le (h.half r)

def Interior.bias (h : Interior D w) (r : Ready D) : Dist I where
  wt i := w i/total w
  pos i := div_nonneg (by linarith [h.lower i]) (h.total_pos r).le
  total := by rw [← sum_div]; exact div_self (h.total_pos r).ne'
