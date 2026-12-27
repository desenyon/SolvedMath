module
public import M.State

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Spectral Finset
open scoped ComplexOrder
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] [DecidableEq I] {A Q U : Sq I} {a : I → ℝ}
def Axis (Q : Sq I) := ∃ (U : Sq I) (i : I), Orth U ∧ Q = proj (U.col i)

theorem Orth.axis (u : Orth U) (i : I) : Axis (proj (U.col i)) := ⟨U,i,u,rfl⟩

theorem axis_trace (U A : Sq I) (i : I) :
    (A * proj (U.col i)).trace = (Uᴴ * A * U) i i := by
  rw [← proj_congr,← Matrix.mul_assoc,trace_mul_comm _ Uᴴ]
  simp only [← Matrix.mul_assoc,basic,trace_mul_single]
  simp

theorem Axis.trace (q : Axis Q) : Q.trace = 1 := by
  obtain ⟨U,i,u,rfl⟩ := q
  simpa [show Uᴴ * U = 1 from u] using axis_trace U 1 i

theorem Axis.symm (q : Axis Q) : Qᴴ = Q := by
  obtain ⟨U,i,u,rfl⟩ := q
  rw [← proj_congr]
  simp [basic,Matrix.mul_assoc]

theorem Axis.sandwich (q : Axis Q) (A : Sq I) :
    Q * A * Q = (A*Q).trace • Q := by
  obtain ⟨U,i,u,rfl⟩ := q
  rw [axis_trace,← proj_congr]
  have e : basic i * (Uᴴ * A * U) * basic i = (Uᴴ * A * U) i i • basic i := by
    simp [basic,smul_single]
  calc
    _ = U * (basic i * (Uᴴ * A * U) * basic i) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e,Matrix.mul_smul,Matrix.smul_mul]

theorem Axis.square (q : Axis Q) : Q * Q = Q := by simpa [q.trace] using q.sandwich 1

theorem Axis.real (q : Axis Q) (p : A.IsHermitian) : (rt (A*Q) : ℂ) = (A*Q).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (A*Q).trace = _
  rw [← trace_conjTranspose,conjTranspose_mul,q.symm,p.eq,trace_mul_comm]

theorem Orth.eig (u : Orth U) (a : I → ℝ) (i : I) :
    rep U a * proj (U.col i) = (a i:ℂ) • proj (U.col i) := by
  let D := diagonal (fun j => (a j:ℂ))
  have e : D * basic i = (a i:ℂ) • basic i := by
    ext l k
    by_cases hl : l = i
    · subst l;simp [D,diagonal_mul]
    · simp [D,basic,diagonal_mul,Ne.symm hl,Matrix.single]
  rw [← proj_congr,rep]
  calc
    _ = U * (D * basic i) * Uᴴ := by
      rw [Matrix.mul_assoc _ Uᴴ,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,
        show Uᴴ * U = 1 from u,one_mul]
      simp only [D,Matrix.mul_assoc]
    _ = _ := by rw [e,Matrix.mul_smul,Matrix.smul_mul]

theorem Orth.own (u : Orth U) (a : I → ℝ) (i : I) (n : ℕ) :
    rt (rep U a ^ n * proj (U.col i)) = a i^n := by
  rw [u.pow,u.eig,rt,trace_smul,(u.axis i).trace,smul_eq_mul,mul_one,Complex.ofReal_re]

def weights (U : Sq I) (i : I) (j : I) := Complex.normSq (U i j)

theorem Orth.simplex (u : Orth U) (i : I) : Simplex (weights U i) :=
  ⟨fun _ => Complex.normSq_nonneg _,u.weight i⟩

theorem rep_entry (U : Sq I) (a : I → ℝ) (i : I) :
    (rep U a) i i = ↑(avg (weights U i) a) := by
  rw [rep,Matrix.mul_apply,avg,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  simp [weights,mul_diagonal,Complex.normSq_eq_conj_mul_self]
  ring

theorem Orth.avg (u : Orth U) (a : I → ℝ) (V : Sq I) (i : I) (n : ℕ) :
    rt ((rep U a)^n * proj (V.col i)) =
      Spectral.avg (weights (Vᴴ * U) i) (fun j => a j^n) := by
  rw [rt,u.pow,axis_trace,rep_congr,rep_entry,Complex.ofReal_re]

def tau (A Q : Sq I) := mass (rt (A^2)) (rt (A^3)) (rt (A*Q)) (rt (A^2*Q)) (rt (A^3*Q))
def rate (A : Sq I) (m : ℝ) := fee m (rt (A^2)) (rt (A^3))

theorem Orth.moments (u : Orth U) (d : Simplex a) (k : I) (hk : ∀ j, a j ≤ a k)
    (q : Axis Q) : Moments (a k) (t2 a) (t3 a)
      (rt (rep U a*Q)) (rt ((rep U a)^2*Q)) (rt ((rep U a)^3*Q)) := by
  obtain ⟨V,i,v,rfl⟩ := q
  rw [u.avg a V i 2,u.avg a V i 3,show rt (rep U a * proj (V.col i)) =
    Spectral.avg (weights (Vᴴ*U) i) a by simpa using u.avg a V i 1]
  exact d.moments k hk ((v.tr.times u).simplex i)

theorem Orth.tau_own (u : Orth U) (a : I → ℝ) (i : I) :
    tau (rep U a) (proj (U.col i)) =
      1-B (a i) (t2 a) (t3 a) := by
  rw [tau,u.rt_pow,u.rt_pow,u.own a i 2,u.own a i 3,
    show rt (rep U a*proj (U.col i)) = a i by simpa using u.own a i 1]
  unfold mass dir B t2 t3 P
  ring

theorem State.tau_nonneg (s : State A) (q : Axis Q) : 0 ≤ tau A Q := by
  obtain ⟨U,a,u,d,rfl⟩ := s.spectral
  have ne : (univ : Finset I).Nonempty := by
    obtain ⟨V,i,_⟩ := q
    exact ⟨i,mem_univ _⟩
  obtain ⟨k,_,hk⟩ := exists_max_image univ a ne
  have hm j := hk j (mem_univ j)
  rw [tau,u.rt_pow,u.rt_pow]
  exact ((u.moments d k hm q).mass_id (d.row k hm)).2
end Bethe
