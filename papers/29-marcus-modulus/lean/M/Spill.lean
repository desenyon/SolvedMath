module
public import M.Excise
public import M.Balance

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix Real
variable {I : Type} [Fintype I] [LinearOrder I]

def squared (A : Matrix (I × Bool) (I × Bool) ℂ) (i j : I × Bool) := ‖A i j‖^2

def rowEnergy (A : Matrix (I × Bool) (I × Bool) ℂ)
    (u : I × Bool → ℝ) (i : I) (a : Bool) (j : I) :=
  squared A (i,a) (j,false)*u (j,false) + squared A (i,a) (j,true)*u (j,true)

def spill (A : Matrix (I × Bool) (I × Bool) ℂ) (u : I × Bool → ℝ) (i : I) (a : Bool) :=
  ∑ j ∈ univ.erase i, rowEnergy A u i a j

def center (u : I × Bool → ℝ) (i : I) := √(u (i,false)*u (i,true))

def reach (C : Matrix I I ℝ) (u : I × Bool → ℝ) (i : I) :=
  ∑ j ∈ univ.erase i, C i j*center u j

variable {A : Matrix (I × Bool) (I × Bool) ℂ} {u : I × Bool → ℝ} (hu : ∀ i, 0 < u i)
include hu

omit [Fintype I] [LinearOrder I] in
theorem center_pos (i : I) : 0 < center u i := sqrt_pos.mpr (mul_pos (hu _) (hu _))

omit [Fintype I] [LinearOrder I] in
theorem energy_nn (i : I) (a : Bool) (j : I) : 0 ≤ rowEnergy A u i a j :=
  add_nonneg (mul_nonneg (sq_nonneg _) (hu _).le) (mul_nonneg (sq_nonneg _) (hu _).le)

omit [Fintype I] [LinearOrder I] in
theorem energy_cross (i j : I) :
    modulusP A i j * center u j ≤
      √(rowEnergy A u i false j) * √(rowEnergy A u i true j) := by
  let a := ‖A (i,false) (j,false)‖
  let b := ‖A (i,false) (j,true)‖
  let c := ‖A (i,true) (j,false)‖
  let d := ‖A (i,true) (j,true)‖
  let s := u (j,false)
  let t := u (j,true)
  have he : modulusP A i j ≤ a*d+b*c := by
    change ‖outerP _ _ _‖ ≤ _
    rw [outerP_expr]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
  apply le_trans (mul_le_mul_of_nonneg_right he (center_pos hu j).le)
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,mul_pow,sq_sqrt (energy_nn hu i false j),sq_sqrt (energy_nn hu i true j),
    center,sq_sqrt (mul_pos (hu _) (hu _)).le]
  change (a*d+b*c)^2 * (s*t) ≤ (a^2*s+b^2*t)*(c^2*s+d^2*t)
  nlinarith only [sq_nonneg (a*c*s-b*d*t)]

theorem reach_sq (i : I) :
    reach (modulusP A) u i ^2 ≤ spill A u i false * spill A u i true := by
  have e := (sum_le_sum (s:=univ.erase i) (fun j _ => energy_cross (A:=A) hu i j)).trans
    (sum_sqrt_mul_sqrt_le _ (energy_nn hu i false) (energy_nn hu i true))
  have he : 0 ≤ reach (modulusP A) u i :=
    sum_nonneg fun j _ => mul_nonneg (norm_nonneg (outerP A i j)) (center_pos hu j).le
  have h := pow_le_pow_left₀ he e 2
  rwa [mul_pow,sq_sqrt (sum_nonneg fun j _ => energy_nn hu i false j),
    sq_sqrt (sum_nonneg fun j _ => energy_nn hu i true j)] at h

theorem reach_pos {C : Matrix I I ℝ} (h : Cor C) (hn : NoIsolates C) (i : I) :
    0 < reach C u i := by
  obtain ⟨j,ne,hj⟩ := hn i
  exact sum_pos' (fun k _ => mul_nonneg (h.nn _ _) (center_pos hu k).le)
    ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mul_pos hj (center_pos hu _)⟩

omit hu
variable {D : Type} [Fintype D] {V : I × Bool → D → ℂ}

theorem frame.expand (h : frame V) (u : I × Bool → ℝ) (i : I) (a : Bool) :
    ∑ j, squared (gram V) (i,a) j * u j = u (i,a) + spill (gram V) u i a := by
  have he (j : I) :
      ∑ b : Bool, squared (gram V) (i,a) (j,b)*u (j,b) = rowEnergy (gram V) u i a j := by
    rw [Fintype.sum_bool,add_comm]; rfl
  rw [Fintype.sum_prod_type]
  simp only [he]
  rw [←add_sum_erase univ _ (mem_univ i)]
  have ha : rowEnergy (gram V) u i a i = u (i,a) := by
    cases a <;> simp [rowEnergy,squared,-gram_apply,h.entry]
  rw [ha]; rfl

theorem frame.surplus (h : frame V) (hn : NoIsolates (modulusP (gram V))) (z : I × Bool) :
    1 < ∑ j, squared (gram V) z j := by
  let u := fun _ : I × Bool => (1:ℝ)
  have ho : ∀ i, 0 < u i := fun _ => zero_lt_one
  obtain ⟨i,a⟩ := z
  have hp := (pow_pos (reach_pos ho h.cor hn i) 2).trans_le (reach_sq ho i)
  have he := h.expand u i a
  simp only [u,mul_one] at he
  rw [he,lt_add_iff_pos_right]
  have hx (b : Bool) : 0 ≤ spill (gram V) u i b :=
    sum_nonneg fun _ _ => energy_nn ho _ _ _
  cases a
  · exact pos_of_mul_pos_left hp (hx true)
  · exact pos_of_mul_pos_right hp (hx false)

end Modulus
