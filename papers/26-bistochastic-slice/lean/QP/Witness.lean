module
public import QP.Data
@[expose] public section
noncomputable section
namespace QP
open Matrix Finset
open scoped ComplexOrder

def raw : Sq 6 →ₗ[ℂ] Sq 6 :=
  block P6 J6 1 + block P4 J4 S4 + sand (cm K) + flipped (cm L)

theorem raw_pos {A : Sq 6} (h : A.PosSemidef) : (raw A).PosSemidef :=
  (((block_psd _ _ j6_ok h).add (block_psd _ _ j4_ok h)).add
    (h.mul_mul_conjTranspose_same (cm K))).add
    (h.transpose.mul_mul_conjTranspose_same (cm L))

theorem raw_entries (a b i j : Fin 6) :
    coeff raw a b i j = (numbers a b i j : ℂ) := by
  change coeff (block P6 J6 1) a b i j + coeff (block P4 J4 S4) a b i j +
    (cm K * single a b (1:ℂ) * (cm K)ᴴ) i j +
    (cm L * (single a b (1:ℂ))ᵀ * (cm L)ᴴ) i j = _
  rw [block_entry,block_entry,transpose_single,sand_single,sand_single,←numbers_eq]
  simp [literal]

theorem raw_gamma : gamma (coeff raw) = -256 := by
  rw [show coeff raw = (fun a b i j => (numbers a b i j : ℂ)) from
    funext fun a => funext fun b => funext fun i => funext fun j => raw_entries a b i j,
    evalT_eq,raw_value]
  norm_num

end QP
