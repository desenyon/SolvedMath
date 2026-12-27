module
public import M.Basis
public import M.Moments
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Spectral
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I] [DecidableEq I] {A U : Sq I} {a : I → ℝ}

def rt (M : Sq I) := M.trace.re
def F (M : Sq I) := energy (rt M) (rt (M^2)) (rt (M^3))
def State (M : Sq I) := M.PosSemidef ∧ M.trace = 1

theorem rep_psd (U : Sq I) (ha : ∀ i, 0 ≤ a i) : (rep U a).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨ha i,rfl⟩

theorem spectral (p : A.PosSemidef) : ∃ (U : Sq I) (a : I → ℝ), Orth U ∧
    (∀ i, 0 ≤ a i) ∧ A = rep U a := by
  let U : Sq I := p.isHermitian.eigenvectorUnitary
  have e : Orth U := by
    have h : U ∈ Matrix.unitaryGroup I ℂ := p.isHermitian.eigenvectorUnitary.property
    simpa [Orth,Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
  refine ⟨U,p.isHermitian.eigenvalues,e,p.eigenvalues_nonneg,?_⟩
  simpa [rep,U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
    using p.isHermitian.spectral_theorem

theorem Orth.trace (u : Orth U) (a : I → ℝ) :
    (rep U a).trace = ↑(∑ j, a j) := by
  rw [rep,trace_mul_cycle,show Uᴴ * U = 1 from u,one_mul,trace_diagonal,Complex.ofReal_sum]

theorem Orth.pow (u : Orth U) (a : I → ℝ) (n : ℕ) :
    (rep U a)^n = rep U (fun j => a j^n) := by
  induction n with
  | zero => simp [rep,u.rev]
  | succ n ih =>
    rw [pow_succ,ih]
    unfold rep
    rw [Matrix.mul_assoc _ Uᴴ,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,
      show Uᴴ * U = 1 from u,one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,
      diagonal_mul_diagonal]
    simp [pow_succ]

theorem Orth.rt_pow (u : Orth U) (a : I → ℝ) (n : ℕ) :
    rt ((rep U a)^n) = ∑ j, a j^n := by rw [rt,u.pow,u.trace,Complex.ofReal_re]

theorem Orth.state (u : Orth U) (d : Simplex a) : State (rep U a) :=
  ⟨rep_psd _ d.pos,by rw [u.trace,d.total,Complex.ofReal_one]⟩

theorem State.spectral (s : State A) :
    ∃ (U : Sq I) (a : I → ℝ), Orth U ∧ Simplex a ∧ A = rep U a := by
  obtain ⟨U,a,u,p,e⟩ := Bethe.spectral s.1
  refine ⟨U,a,u,⟨p,?_⟩,e⟩
  apply Complex.ofReal_injective
  rw [← u.trace,← e,s.2,Complex.ofReal_one]

omit [DecidableEq I] in
theorem State.rt_eq (s : State A) : Bethe.rt A = 1 := by rw [Bethe.rt,s.2,Complex.one_re]

theorem State.F_eq (s : State A) : F A = h (rt (A^2)) (rt (A^3)) := by
  rw [F,s.rt_eq];simp [energy,h]

theorem Orth.F_eq (u : Orth U) (d : Simplex a) : F (rep U a) = h (t2 a) (t3 a) := by
  rw [(u.state d).F_eq,u.rt_pow,u.rt_pow];rfl

theorem State.F_pos (s : State A) : 0 < F A := by
  obtain ⟨U,a,u,d,rfl⟩ := s.spectral
  rw [u.F_eq d];exact d.hpos

theorem F_zero : F (0 : Sq I) = 0 := by norm_num [F,rt,energy]

theorem F_scale (A : Sq I) {s : ℝ} (hs : 0 < s) : F ((s : ℂ) • A) = s^2*F A := by
  have e (M : Sq I) (x : ℝ) : rt ((x:ℂ) • M) = x*rt M := by
    simp [rt,trace_smul]
  unfold F
  rw [smul_pow,smul_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,e,e,e]
  unfold energy
  by_cases h : rt A = 0
  · simp [h]
  field_simp

omit [DecidableEq I] in
theorem trace_cast (p : A.PosSemidef) : (rt A : ℂ) = A.trace := by
  apply Complex.conj_eq_iff_re.mp
  change star A.trace = _
  rw [← trace_conjTranspose,p.isHermitian.eq]

theorem normalize (p : A.PosSemidef) (ne : A ≠ 0) :
    ∃ (s : ℝ) (B : Sq I), 0 < s ∧ State B ∧ A = (s : ℂ) • B := by
  have e := trace_cast p
  have h : 0 < rt A := lt_of_le_of_ne (Complex.nonneg_iff.mp p.trace_nonneg).1
    (fun k => ne (p.trace_eq_zero_iff.mp (by rw [← e,← k,Complex.ofReal_zero])))
  obtain ⟨U,a,u,ha,ea⟩ := spectral p
  have eq : (∑ i, a i) = rt A := by rw [ea,rt,u.trace,Complex.ofReal_re]
  let b := fun i => (rt A)⁻¹*a i
  have d : Simplex b := ⟨fun i => mul_nonneg (by positivity) (ha i),
    by unfold b;rw [← mul_sum,eq,inv_mul_cancel₀ h.ne']⟩
  refine ⟨rt A,rep U b,h,u.state d,?_⟩
  conv_lhs => rw [ea]
  rw [rep_sum,rep_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,show (rt A:ℂ)*(b i:ℂ) = a i by
    rw [← Complex.ofReal_mul,show rt A*b i=a i by unfold b;field_simp]]

theorem F_nonneg (p : A.PosSemidef) : 0 ≤ F A := by
  by_cases e : A = 0
  · rw [e,F_zero]
  obtain ⟨s,B,hs,hb,rfl⟩ := normalize p e
  rw [F_scale B hs]
  exact mul_nonneg (sq_nonneg _) hb.F_pos.le
end Bethe
