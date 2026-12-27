module
public import M.Axis

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Spectral
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [DecidableEq I] {A Q : Sq I}

def shift (Q : Sq I) (r : ℝ) := 1+(r:ℂ) • Q
def move (A Q : Sq I) (r : ℝ) := shift Q r * A * shift Q r
def step (r : ℝ) := 2*r+r^2

theorem move_eq (A Q : Sq I) (r : ℝ) :
    move A Q r = A+(r:ℂ) • (Q*A+A*Q)+((r:ℂ)^2) • (Q*A*Q) := by
  simp only [move,shift,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,sq]
  abel

theorem Axis.moved (q : Axis Q) (p : A.PosSemidef) (r : ℝ) : (move A Q r).PosSemidef := by
  have e : (shift Q r)ᴴ = shift Q r := by simp [shift,q.symm]
  simpa only [e,move] using p.mul_mul_conjTranspose_same (shift Q r)

theorem Axis.shift_mul (q : Axis Q) (r : ℝ) :
    shift Q r * shift Q r = 1+(step r:ℂ) • Q := by
  simp only [shift,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,
    Matrix.smul_mul,q.square,smul_add,smul_smul]
  rw [step,two_mul,sq,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,add_smul,add_smul]
  abel

theorem Axis.tr_move (q : Axis Q) (A : Sq I) (r : ℝ) :
    (move A Q r).trace = A.trace + (step r:ℂ)*(A*Q).trace := by
  rw [move,trace_mul_cycle, q.shift_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    trace_add,trace_smul,smul_eq_mul,trace_mul_comm Q A]

theorem Axis.sq_move (q : Axis Q) (A : Sq I) (r : ℝ) :
    ((move A Q r)^2).trace = (A^2).trace + 2*(step r:ℂ)*(A^2*Q).trace +
      (step r:ℂ)^2*(A*Q).trace^2 := by
  have e : (move A Q r ^ 2).trace = ((A+(step r:ℂ) • (A*Q))^2).trace := by
    have k : A+(step r:ℂ) • (A*Q) = A * (shift Q r * shift Q r) := by
      rw [q.shift_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    rw [k,sq,sq,move]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (shift Q r)]
    simp only [Matrix.mul_assoc]
  have k : A*Q * (A*Q) = (A*Q).trace • (A*Q) := by
    rw [Matrix.mul_assoc A Q,← Matrix.mul_assoc Q,q.sandwich,Matrix.mul_smul]
  rw [e,sq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,k]
  simp only [trace_add,trace_smul,smul_eq_mul]
  rw [trace_mul_comm (A*Q) A,← Matrix.mul_assoc A A Q,sq A]
  ring

theorem tr_cube (A B : Sq I) (r : ℂ) :
    ((A+r • B)^3).trace = (A^3).trace + 3*r*(A*A*B).trace+
      3*r^2*(A*(B*B)).trace+r^3*(B^3).trace := by
  have e1 : (A*B*A).trace = (A*A*B).trace := trace_mul_cycle _ _ _
  have e2 : (B*A*A).trace = (A*A*B).trace := (trace_mul_cycle _ _ _).trans e1
  have e3 : (B*A*B).trace = (A*B*B).trace := (trace_mul_cycle _ _ _).symm
  have e4 : (B*B*A).trace = (A*B*B).trace := trace_mul_cycle _ _ _
  rw [← Matrix.mul_assoc A B B]
  simp only [show (3:ℕ)=2+1 from rfl,pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,e1,e2,e3,e4]
  ring

theorem Axis.cu_move (q : Axis Q) (A : Sq I) (r : ℝ) :
    ((move A Q r)^3).trace = (A^3).trace + 3*(step r:ℂ)*(A^3*Q).trace +
      3*(step r:ℂ)^2*(A*Q).trace*(A^2*Q).trace+(step r:ℂ)^3*(A*Q).trace^3 := by
  have e : (move A Q r ^ 3).trace = ((A+(step r:ℂ) • (A*Q))^3).trace := by
    have k : A+(step r:ℂ) • (A*Q) = A * (shift Q r * shift Q r) := by
      rw [q.shift_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    rw [k]
    simp only [move,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
    rw [trace_mul_comm (shift Q r)]
    simp only [Matrix.mul_assoc]
  have k : A*Q * (A*Q) = (A*Q).trace • (A*Q) := by
    rw [Matrix.mul_assoc A Q,← Matrix.mul_assoc Q,q.sandwich,Matrix.mul_smul]
  rw [e,tr_cube,show (A*Q)^3 = A*Q*(A*Q)*(A*Q) by rw [pow_succ,sq],k,
    Matrix.smul_mul,k,Matrix.mul_smul,trace_smul,trace_smul,trace_smul]
  simp only [smul_eq_mul,show A^3 = A*A*A by rw [pow_succ,sq],sq A,Matrix.mul_assoc]
  ring
end Bethe
