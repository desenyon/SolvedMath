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

theorem raw_gamma : gamma (coeff raw) = -1024 := by
  rw [show coeff raw = (fun a b i j => (numbers a b i j : ℂ)) from
    funext fun a => funext fun b => funext fun i => funext fun j => raw_entries a b i j,
    evalT_eq,raw_value]
  norm_num

def diagD (i : Fin 6) : ℂ := if i = 0 then 1 + Complex.I else 1

theorem d_weight (i : Fin 6) : diagD i * star (diagD i) = (wt i : ℂ) := by
  by_cases hi : i = 0
  · simp [diagD,wt,hi]
    linear_combination -Complex.I_mul_I
  · simp [diagD,wt,hi]

def witness : Sq 6 →ₗ[ℂ] Sq 6 :=
  (8:ℂ)⁻¹ • ((sand (diagonal diagD)).comp raw)

theorem witness_entries (a b i j : Fin 6) :
    coeff witness a b i j = (8:ℂ)⁻¹ * (diagD i * star (diagD j)) * coeff raw a b i j := by
  change (8:ℂ)⁻¹ * (diagonal diagD * raw _ * (diagonal diagD)ᴴ) i j = _
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul,coeff]
  simp only [Pi.star_apply]
  ring

theorem witness_pos {A : Sq 6} (h : A.PosSemidef) : (witness A).PosSemidef := by
  have ht : (0:ℂ) ≤ (8:ℂ)⁻¹ := inv_nonneg.mpr (by norm_num)
  exact ((raw_pos h).mul_mul_conjTranspose_same (diagonal diagD)).smul ht

theorem witness_unital : witness 1 = 1 := by
  have e : (1 : Sq 6) = ∑ a, single a a (1:ℂ) := by
    ext i j
    rw [Matrix.sum_apply,sum_eq_single i]
    · simp [one_apply,single_apply]
    · intro k _ hk; simp [hk]
    · simp
  ext i j
  conv_lhs => rw [e,map_sum,Matrix.sum_apply]
  change ∑ a, coeff witness a a i j = _
  simp only [witness_entries,raw_entries,←mul_sum,←Int.cast_sum,one_apply]
  have h : (wt i : ℂ) * ↑(∑ a, numbers a a i j) = if i = j then (8:ℂ) else 0 := by
    rw [←Int.cast_mul,rows]; split <;> norm_num
  by_cases hij : i = j
  · subst j
    rw [d_weight,mul_assoc,h]
    norm_num
  · rw [ite_eq_right hij] at h ⊢
    have hn : (wt i : ℂ) ≠ 0 := by unfold wt; split <;> norm_num
    rw [(mul_eq_zero.mp h).resolve_left hn,mul_zero]

theorem trace_unit (a b : Fin 6) :
    (witness (single a b 1)).trace = (single a b (1:ℂ)).trace := by
  change ∑ i, coeff witness a b i i = _
  simp only [witness_entries,d_weight,raw_entries,mul_assoc,← mul_sum,←Int.cast_mul,
    ←Int.cast_sum,cols]
  by_cases h : a = b
  · subst b; norm_num
  · rw [trace_single_eq_of_ne _ _ _ h,ite_eq_right h]; norm_num

theorem witness_trace (A : Sq 6) : (witness A).trace = A.trace := by
  induction A using Matrix.induction_on with
  | h_add X Y h k => rw [map_add,trace_add,h,k,trace_add]
  | h_std_basis i j x =>
    rw [show single i j x = x • single i j (1:ℂ) by simp,map_smul,trace_smul,trace_unit,trace_smul]

end QP
