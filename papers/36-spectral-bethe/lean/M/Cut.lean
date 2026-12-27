module
public import M.Flow

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Spectral Real
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [DecidableEq I] {A U Q : Sq I}

def cut (U : Sq I) (i : I) (A : Sq I) : Sq (Gone i) := chop i (Uᴴ * A * U)
def rest (U : Sq I) (i : I) : Matrix I (Gone i) ℂ := U.submatrix id Subtype.val

omit [DecidableEq I] in
theorem cut_eq (U : Sq I) (i : I) (A : Sq I) : cut U i A = (rest U i)ᴴ * A * rest U i := by
  ext j k
  simp [cut,chop,rest,Matrix.mul_apply]

omit [DecidableEq I] in
theorem cut_psd (U : Sq I) (i : I) (p : A.PosSemidef) : (cut U i A).PosSemidef := by
  rw [cut_eq]
  exact p.conjTranspose_mul_mul_same _

theorem Orth.rest_left (u : Orth U) (i : I) : (rest U i)ᴴ * rest U i = 1 := by
  ext j k
  have e := u.col_dot j.val k.val
  simpa [star,dotProduct,rest,Matrix.mul_apply,one_apply,Subtype.val_inj] using e

theorem Orth.rest_right (u : Orth U) (i : I) : rest U i * (rest U i)ᴴ =
    shift (proj (U.col i)) (-1) := by
  ext j k
  rw [Matrix.mul_apply]
  change (∑ l : Gone i, U j l * star (U k l)) = _
  rw [← Finset.sum_subtype (univ.erase i)
    (p:=fun l => l ≠ i) (f:=fun l => U j l * star (U k l)) (by simp)]
  rw [sum_erase_eq_sub (mem_univ i)]
  have e := congrArg (fun M : Sq I => M j k) u.rev
  simp only [Matrix.mul_apply,conjTranspose_apply] at e
  rw [e]
  simp [shift,proj,sub_eq_add_neg,vecMulVec_apply]

theorem Orth.expand (u : Orth U) (i : I) (A : Sq I) :
    move A (proj (U.col i)) (-1) = rest U i * cut U i A * (rest U i)ᴴ := by
  rw [move,← u.rest_right,cut_eq]
  simp only [Matrix.mul_assoc]

theorem Orth.trace_cut (u : Orth U) (i : I) (A : Sq I) (n : ℕ) :
    ((move A (proj (U.col i)) (-1))^(n+1)).trace = ((cut U i A)^(n+1)).trace := by
  let R := rest U i
  let C := cut U i A
  have he : (R*C*Rᴴ)^(n+1) = R*C^(n+1)*Rᴴ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,pow_succ C (n+1)]
      have e : Rᴴ*R = 1 := u.rest_left _
      rw [Matrix.mul_assoc _ Rᴴ,← Matrix.mul_assoc Rᴴ,← Matrix.mul_assoc Rᴴ,e,one_mul]
      simp only [Matrix.mul_assoc]
  rw [u.expand,he,trace_mul_cycle,show Rᴴ*R = 1 from u.rest_left _,one_mul]

theorem Orth.F_cut (u : Orth U) (i : I) (A : Sq I) :
    F (cut U i A) = F (move A (proj (U.col i)) (-1)) := by
  have h := u.trace_cut i A 0
  simp only [zero_add,pow_one] at h
  unfold F rt
  rw [h,u.trace_cut i A 1,u.trace_cut i A 2]

theorem cut_bound {V : Sq I} {a : I → ℝ} (v : Orth V) (d : Simplex a)
    (k : I) (hk : ∀ j, a j ≤ a k) (u : Orth U) (i : I) :
    F (cut U i (rep V a)) ≤ F (rep V a) *
      exp (-rate (rep V a) (a k)*tau (rep V a) (proj (U.col i))) := by
  have q := u.axis i
  have s := v.state d
  have a' := v.moments d k hk q
  rw [u.F_cut]
  rcases (a'.xm.trans (d.le k)).eq_or_lt with hq|hq
  · have p := q.moved s.1 (-1)
    have e := q.rt_move s (-1)
    rw [hq] at e
    have h0 : rt (move (rep V a) (proj (U.col i)) (-1)) = 0 := by norm_num [step] at e;exact e
    have hh := p.trace_eq_zero_iff.mp (by rw [← trace_cast p,h0,Complex.ofReal_zero])
    rw [hh,F_zero]
    exact mul_nonneg s.F_pos.le (exp_pos _).le
  rw [q.F_cut s,v.F_eq d,tau,rate,v.rt_pow,v.rt_pow]
  exact a'.loss (d.row k hk) hq
end Bethe
