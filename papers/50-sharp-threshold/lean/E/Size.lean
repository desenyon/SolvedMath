module
public import E.Column

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical

structure Data where
  e : ℝ
  c : ℝ
  B : ℝ
  N : ℝ
  l : ℝ
  K : ℝ
  a : ℝ
  J : ℝ
  o : ℝ
  u : ℝ

namespace Data
variable (D : Data)

structure Ready : Prop where
  ep : 0 < D.e
  eu : D.e ≤ 1/1000
  cp : 0 < D.c
  cu : D.c ≤ 1
  bu : 1 ≤ D.B
  np : 1 ≤ D.N
  nb : 4 ≤ D.e*D.N
  lp : 0 < D.l
  lu : 2*D.l*D.K ≤ 1
  thick : 4 ≤ D.e*(D.l*D.e*(D.e*D.N))
  cutoff : 4 ≤ D.K
  far : 1 ≤ D.e*D.K
  tail : exp (-(D.e^2/8)*D.K) ≤ 1/D.N^2
  op : 0 ≤ D.o
  ou : D.o ≤ D.e/4
  bias : faded D.e (D.l*D.e*(D.e*D.N)) ≤ D.o
  up : 0 ≤ D.u
  rem : faded D.e (D.l*((1-D.e)*D.N)) ≤ D.u/D.N
  ap : 0 < D.a
  big : 100 ≤ D.c*D.J
  tiny : D.a*(D.J+4) ≤ D.e/4

variable {D}

theorem Ready.Np (h : Ready D) : 0 < D.N := by linarith [h.np]
theorem Ready.Bp (h : Ready D) : 0 < D.B := by linarith [h.bu]
theorem Ready.half (h : Ready D) : D.e ≤ 1/2 := by linarith [h.eu]
theorem Ready.Jp (h : Ready D) : 0 < D.J :=
  pos_of_mul_pos_right (by linarith [h.big] : 0 < D.c*D.J) h.cp.le
theorem Ready.low (h : Ready D) : 2*D.l ≤ 1 := by
  nlinarith [h.cutoff,h.lu,h.lp]

variable {n m : ℕ}
def total (w : Fin n → ℝ) := ∑ i, w i

structure Fits (D : Data) (w : Fin n → ℝ) : Prop where
  lower : ∀ i, 1 ≤ w i
  upper : ∀ i, w i ≤ D.B
  cap : total w ≤ D.N

structure Interior (D : Data) (w : Fin n → ℝ) : Prop extends Fits D w where
  many : D.e*D.N ≤ n
  full : (1-D.e)*D.N ≤ total w

variable {w : Fin n → ℝ}

theorem Fits.floor (h : Fits D w) : (n:ℝ) ≤ total w := by
  simpa [total] using sum_le_sum (s:=univ) fun i _ => h.lower i

theorem Interior.scale (h : Ready D) (z : Interior D w) :
    D.N/2 ≤ ratio D.e w := by
  have t := mul_le_mul_of_nonneg_left (z.floor.trans z.cap) h.ep.le
  have a := mul_le_mul_of_nonneg_right h.eu h.Np.le
  rw [ratio,show size (Fin n) = (n:ℝ) by simp [size]]
  change D.N/2 ≤ total w - _
  linarith only [z.full,t,a,h.Np]

def Interior.bias (h : Ready D) (z : Interior D w) : Dist (Fin n) where
  wt i := (w i-D.e)/ratio D.e w
  pos i := div_nonneg (by linarith [z.lower i,h.eu]) (by linarith [z.scale h,h.Np])
  total := by
    rw [← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm _ D.e]
    exact div_self (by linarith [z.scale h,h.Np] : ratio D.e w ≠ 0)

theorem Interior.bias_le (h : Ready D) (z : Interior D w) (i : Fin n) :
    (z.bias h).wt i ≤ 2*D.B/D.N := by
  change (w i-D.e)/ratio D.e w ≤ _
  rw [div_le_div_iff₀ (by linarith [z.scale h,h.Np]) h.Np]
  linarith only [mul_le_mul_of_nonneg_right (z.upper i) h.Np.le,
    mul_le_mul_of_nonneg_left (z.scale h) h.Bp.le,mul_pos h.ep h.Np]

def mist (D : Data) (n : ℝ) := faded D.e (D.l*D.e*n)

theorem faded_anti {e x y : ℝ} (a : e ≤ 1) (b : x ≤ y) :
    faded e y ≤ faded e x := exp_le_exp.mpr
  (mul_le_mul_of_nonpos_left b (by linarith))

theorem Interior.mist_le (h : Ready D) (z : Interior D w) : D.mist n ≤ D.o :=
  (faded_anti (by linarith [h.eu]) (mul_le_mul_of_nonneg_left z.many
    (mul_pos h.lp h.ep).le)).trans h.bias

theorem Interior.layer (h : Ready D) (z : Interior D w) :
    Layer D.e D.l w (z.bias h) (D.mist n) (D.u/D.N) := by
  have a := h.ep
  have b := h.lp
  have x : size (Fin n) = (n:ℝ) := by simp [size]
  refine ⟨a,h.half,b,z.lower,?_,?_,?_,?_,?_⟩
  · intro i
    exact mul_div_cancel₀ _ (by linarith [z.scale h,h.Np] : ratio D.e w ≠ 0)
  · rw [x]
    exact h.thick.trans (by gcongr; exact z.many)
  · refine h.thick.trans (mul_le_mul_of_nonneg_left ?_ a.le)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.le
    apply le_trans _ (z.scale h)
    linarith only [h.Np,mul_le_mul_of_nonneg_right h.half h.Np.le,
      mul_le_mul_of_nonneg_right h.half (mul_pos h.ep h.Np).le]
  · rw [x];rfl
  · apply le_trans _ h.rem
    rw [mist,faded,faded,← exp_add,faded,exp_le_exp,ratio,x]
    have hf := z.full
    unfold total at hf
    linarith only [mul_le_mul_of_nonneg_left hf
      (mul_nonneg (show 0 ≤ 1-D.e by linarith [h.eu]) b.le)]
