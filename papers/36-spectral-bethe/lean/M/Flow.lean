module
public import M.Trace

@[expose] public section
noncomputable section
namespace Bethe
open Spectral Matrix
open scoped ComplexOrder
set_option maxHeartbeats 2000000
variable {I : Type*} [Fintype I] [DecidableEq I] {A Q : Sq I}

def flow (t z x y w r : ℝ) :=
  energy (1+step r*x) (t+2*step r*y+step r^2*x^2)
    (z+3*step r*w+3*step r^2*x*y+step r^3*x^3)

theorem Axis.rt_move (q : Axis Q) (s : State A) (r : ℝ) :
    rt (move A Q r) = 1+step r*rt (A*Q) := by
  rw [rt,q.tr_move,s.2,← q.real s.1.isHermitian]
  simp

theorem Axis.F_move (q : Axis Q) (s : State A) (r : ℝ) :
    F (move A Q r) =
    flow (rt (A^2)) (rt (A^3)) (rt (A*Q)) (rt (A^2*Q)) (rt (A^3*Q)) r := by
  have p := s.1.isHermitian
  rw [F,q.rt_move s,flow]
  congr 1
  · unfold rt
    rw [q.sq_move,← q.real p,← q.real (p.pow 2)]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_ofNat,
      Complex.add_re,Complex.ofReal_re,rt]
  · unfold rt
    rw [q.cu_move,← q.real p,← q.real (p.pow 2),← q.real (p.pow 3)]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_ofNat,
      Complex.add_re,Complex.ofReal_re,rt]

theorem Axis.F_cut (q : Axis Q) (s : State A) :
    F (move A Q (-1)) =
      reduced (rt (A^2)) (rt (A^3)) (rt (A*Q)) (rt (A^2*Q)) (rt (A^3*Q)) := by
  rw [q.F_move s,flow,reduced]
  congr 1 <;> unfold step <;> ring

theorem step_deriv : HasDerivAt step 2 0 := by
  have i := hasDerivAt_id' (0:ℝ)
  convert ((i.const_mul 2).add (i.pow 2)) using 1
  · rfl
  norm_num

theorem flow_deriv (t z x y w : ℝ) : HasDerivAt (flow t z x y w) (2*dir z x y w) 0 := by
  have S := (step_deriv.mul_const x).const_add 1
  have T := (((step_deriv.const_mul 2).mul_const y).const_add t).add
    ((step_deriv.pow 2).mul_const (x^2))
  have Z := ((((step_deriv.const_mul 3).mul_const w).const_add z).add
    ((((step_deriv.pow 2).const_mul 3).mul_const x).mul_const y)).add
      ((step_deriv.pow 3).mul_const (x^3))
  have E := (((S.pow 3).sub ((S.const_mul 3).mul T)).add (Z.const_mul 2)).const_mul c
  convert T.add (E.div (S.const_mul 6) (by norm_num [step])) using 1
  · rfl
  dsimp [step,dir,b]
  ring

theorem Axis.F_deriv (q : Axis Q) (s : State A) :
    HasDerivAt (fun r => F (move A Q r)) (4*F A*tau A Q) 0 := by
  simp_rw [q.F_move s]
  rw [s.F_eq,tau,mass]
  have pos := s.F_pos
  rw [s.F_eq] at pos
  convert flow_deriv _ _ _ _ _ using 1
  field_simp
  ring
end Bethe
