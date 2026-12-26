module
public import K.Coordinates
@[expose] public section
noncomputable section
namespace Slice
open QP
open Matrix Finset Equiv
open scoped ComplexOrder

variable {n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

def Positive (G : Sq n →ₗ[ℂ] Sq n) := ∀ X : Sq n, X.PosSemidef → (G X).PosSemidef

theorem preserves_sum (h : Positive H) (A : Sq n) : (H (A + Aᴴ)).IsHermitian := by
  have e : A + Aᴴ = (A+1) * (A+1)ᴴ - A * Aᴴ - 1 := by
    simp only [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [e,map_sub,map_sub]
  exact (((h _ (posSemidef_self_mul_conjTranspose _)).isHermitian).sub
    (h _ (posSemidef_self_mul_conjTranspose _)).isHermitian).sub
    (h _ PosSemidef.one).isHermitian

theorem preserves_star (h : Positive H) (A : Sq n) : (H A)ᴴ = H Aᴴ := by
  have e := (preserves_sum h A).eq
  have f := (preserves_sum h (Complex.I • A)).eq
  rw [map_add,conjTranspose_add] at e
  simp only [map_add,conjTranspose_add,conjTranspose_smul,map_smul,
    Complex.star_def,Complex.conj_I,map_neg] at f
  ext i j
  have u := congrArg (fun M : Sq n => M i j) e
  have v := congrArg (fun M : Sq n => M i j) f
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at u v
  linear_combination (1/2:ℂ)*u + (Complex.I/2)*v +
    (((H A)ᴴ i j - (H Aᴴ)ᴴ i j + (H A) i j - (H Aᴴ) i j)/2)*Complex.I_mul_I

theorem conjugate_entry (h : Positive H) (a b i j : Fin n) :
    star (coeff H a b i j) = coeff H b a j i := by
  change ((H (single a b 1))ᴴ) j i = _
  rw [preserves_star h,conjTranspose_single,star_one]; rfl

theorem pos_comp {m : ℕ} (h : Positive H) (U V : Rect m n) : Positive (compMap H U V) := by
  intro X hx
  exact (h _ (hx.mul_mul_conjTranspose_same Vᴴ)).mul_mul_conjTranspose_same U

theorem psingle (i : Fin n) : (single i i (1:ℂ) : Sq n).PosSemidef := by
  rw [single_eq_single_vecMulVec_single]
  simpa using posSemidef_vecMulVec_self_star (Pi.single i (1:ℂ))

def sliceAt (H : Sq n →ₗ[ℂ] Sq n) (i : Fin n) : Sq n := of fun a b => coeff H a b i i

theorem slice_pos (h : Positive H) (i : Fin n) : (sliceAt H i).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact conjugate_entry h b a i i
  intro v
  have hp := (h _ (posSemidef_vecMulVec_self_star (star v))).diag_nonneg (i:=i)
  rw [expand,sum_comm] at hp
  simpa only [dotProduct,mulVec,sliceAt,of_apply,vecMulVec_apply,Pi.star_apply,star_star,
    mul_sum,mul_assoc,mul_left_comm,mul_comm] using hp

theorem trace_pair {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U := (ha.isHermitian.eigenvectorUnitary.val : Sq n)
  let d : Fin n → ℂ := fun i => ha.isHermitian.eigenvalues i
  have hd : A = U * diagonal d * Uᴴ := by
    simpa [U,d,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
      using ha.isHermitian.spectral_theorem
  have hh := hb.conjTranspose_mul_mul_same U
  rw [hd,Matrix.mul_assoc,trace_mul_cycle,Matrix.mul_assoc,←Matrix.mul_assoc,trace]
  apply sum_nonneg
  intro i _
  simp only [diag_apply,mul_diagonal]
  exact mul_nonneg hh.diag_nonneg (show 0 ≤ d i by unfold d; exact_mod_cast ha.eigenvalues_nonneg i)
end Slice
