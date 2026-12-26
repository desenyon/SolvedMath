module
public import N.Disc
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
open scoped ComplexOrder
abbrev I := Fin 4
abbrev Form := Sq I
def Positive (A B C : Form) := (fromBlocks A B Bᴴ C).PosDef

def act (S A : Form) := Sᴴ * A * S

variable {A B C S : Form}

theorem first (h : Positive A B C) : A.PosDef :=
  Matrix.PosDef.submatrix h Sum.inl_injective

theorem last (h : Positive A B C) : C.PosDef :=
  Matrix.PosDef.submatrix h Sum.inr_injective

theorem transform (h : Positive A B C) (hs : S.det ≠ 0) :
    Positive (act S A) (act S B) (act S C) := by
  let L := fromBlocks S 0 0 S
  have hl : L.det ≠ 0 := by
    unfold L; rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hs hs
  have hh := PosDef.conjTranspose_mul_mul_same h (mulVec_injective_of_det_ne_zero hl)
  simpa [Positive,L,fromBlocks_conjTranspose,fromBlocks_multiply,act,Matrix.mul_assoc] using hh

theorem schur (h : Positive 1 B C) : (C - Bᴴ * B).PosDef := by
  let L := fromBlocks (1:Form) (-B) 0 (1:Form)
  have hl : L.det ≠ 0 := by simp [L]
  have ht := PosDef.conjTranspose_mul_mul_same h (mulVec_injective_of_det_ne_zero hl)
  have h' : (fromBlocks (1:Form) 0 0 (C - Bᴴ * B)).PosDef := by
    simpa [L,fromBlocks_conjTranspose,fromBlocks_multiply,sub_eq_add_neg,add_comm] using ht
  exact h'.submatrix Sum.inr_injective

theorem spectral (h : A.IsHermitian) :
    ∃ (U : Form), Uᴴ * U = 1 ∧ act U A = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
  let U : Form := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := by
    have hv : U ∈ Matrix.unitaryGroup I ℂ := h.eigenvectorUnitary.property
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hv
  have e : A = U * diagonal (fun i => (h.eigenvalues i:ℂ)) * Uᴴ := by
    simpa [U,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using h.spectral_theorem
  refine ⟨U,hu,?_⟩
  unfold act
  conv_lhs => rw [e]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem det_act (A S : Form) : (act S A).det = star S.det * A.det * S.det := by
  rw [act,det_mul,det_mul,det_conjTranspose]

theorem unit_det (h : act S A = 1) : S.det ≠ 0 := by
  intro he
  have ht := congrArg Matrix.det h
  rw [det_act,he,mul_zero,det_one] at ht
  exact zero_ne_one ht

theorem act_act (T S A : Form) : act T (act S A) = act (S*T) A := by
  simp [act,Matrix.mul_assoc]

theorem normalize (h : A.PosDef) : ∃ S, act S A = 1 := by
  obtain ⟨U,_,hu⟩ := spectral h.isHermitian
  let d : I → ℂ := fun i => ↑(Real.sqrt (h.isHermitian.eigenvalues i))⁻¹
  refine ⟨U * diagonal d, ?_⟩
  rw [←act_act,hu,act,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  have hd (i : I) : star (d i) * (h.isHermitian.eigenvalues i:ℂ) * d i = 1 := by
    have hp : 0 < h.isHermitian.eigenvalues i := h.eigenvalues_pos i
    have hn : (Real.sqrt (h.isHermitian.eigenvalues i):ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    simp [d]
    field_simp
    exact_mod_cast (Real.sq_sqrt hp.le).symm
  rw [← diagonal_one]
  congr 1
  exact funext hd
end Nakano
