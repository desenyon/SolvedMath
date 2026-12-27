module
public import L.QuadSize
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Lift

abbrev QD := (DR × DR) × DR × DR
def headQ (u x c w j r : DR) := seed u.v x.v c.v w.v j.v r.v
def diffQ (u x c w j r : DR) := seedD u.w x.w c.w w.w j.w r.w (u*c).w

def mixQ (Y Z : Quad) : QD :=
  ((⟨Y.1.1,Z.1.1⟩,⟨Y.1.2,Z.1.2⟩),⟨Y.2.1,Z.2.1⟩,⟨Y.2.2,Z.2.2⟩)

def polyQ (u x c w j r : DR) (i : ℕ) : QD :=
  let a := headQ u x c w j r
  mixQ (solution i a) (rate i a (diffQ u x c w j r))

def nextQ (u x c w j r : DR) (i : ℕ) (S : QD) : QD :=
  let d := D.fix (unit i)
  let A := S.1.1
  let B := S.1.2
  let P := S.2.1
  let Q := S.2.2
  let h := u*c
  if parity i then
    ((D.fix 1 + d*(u*A-x*B-r),d*(A+B)),d*(h*P-w*Q+B),d*(P+c*Q))
  else
    ((d*(A-x*B)-j,d*(A+u*B)),d*(c*P-w*Q+B),d*(P+h*Q))

theorem coef_q (i : ℕ) (a : Data Quad) :
    coef i a = (a (parity i)).1 + unit i • (a (parity i)).2.1 := rfl

theorem move_q (i : ℕ) (a : Data Quad) : move i a = (a (parity i)).2.2 := rfl

theorem quadBound.prove {u x c w j r : DR} (h : quadBound u x c w j r) :
    Bound 36 4 (41/2) 7 (headQ u x c w j r) (diffQ u x c w j r) := by
  obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩ := h
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i hi
    have hu : unit i ≤ 1/2 := by
      rw [unit,one_div,inv_le_inv₀ (by positivity) (by norm_num)]
      have : (36:ℝ) ≤ i := by exact_mod_cast hi
      linarith
    have he := mul_le_mul hu h₃ (abs_nonneg _) (by norm_num)
    have h : |1+unit i*(-r.v)| ≤ 4 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one,abs_mul,abs_of_pos (unit_pos i),abs_neg];linarith
    rw [mul_neg] at h
    rw [coef_q,quad_norm]
    cases parity i <;> simp [headQ,seed,h₁,h]
  · intro i hi
    have he := mul_le_mul (unit_le i) h₄ (abs_nonneg _) zero_le_one
    rw [coef_q,quad_norm]
    cases parity i <;> simp [diffQ,seedD,h₂,abs_mul,abs_of_pos (unit_pos i)];linarith
  · intro i _
    rw [move_q]; exact op_bound' ha _
  intro i _
  rw [move_q]; exact opD_bound hb _

theorem poly_step (u x c w j r : DR) (i : ℕ) :
    polyQ u x c w j r i = nextQ u x c w j r i (polyQ u x c w j r (i+1)) := by
  let a := headQ u x c w j r
  let v := diffQ u x c w j r
  change mixQ (solution i a) (rate i a v) = nextQ u x c w j r i
    (mixQ (solution (i+1) a) (rate (i+1) a v))
  rw [solve_eq i,rate_eq i,coef_q,coef_q,move_q,move_q]
  generalize solution (i+1) a = Y
  generalize rate (i+1) a v = Z
  unfold a v
  unfold nextQ
  cases parity i <;> apply Prod.ext <;> apply Prod.ext <;> apply D.ext <;>
    simp [mixQ,headQ,diffQ,seed,seedD,op,opD,block,blockD,(unit_pos i).ne'] <;> ring
end Lag.Pack
