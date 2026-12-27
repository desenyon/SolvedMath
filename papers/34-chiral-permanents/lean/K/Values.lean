module
public import K.Positive
public import K.Nine
public import K.Eighteen

@[expose] public section
noncomputable section
namespace Orbit
open Matrix Finset Complex
open scoped Kronecker ComplexConjugate ComplexOrder
def reflRows {m : ℕ} (l : Rows m) : Rows m := fun i d => bar (l i d)

theorem gm_refl {m : ℕ} (l : Rows m) : gm (reflRows l) = (gm l)ᵀ := by
  ext i j
  simp only [gm,reflRows,tensors,of_apply,transpose_apply,val_bar,star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def A := gm uv
def B := gm bv
def T := tensors mv nv

theorem A_psd : A.PosSemidef := gm_psd uv
theorem B_psd : B.PosSemidef := gm_psd bv
theorem A_T : Aᵀ = gm cv := (gm_refl uv).symm

theorem aa : (A ⊗ₖ A).permanent = 430137600 := by
  change (tensors uv uv ⊗ₖ gm uv).permanent = _
  rw [from_report uv uv uv _ small_one]
  norm_num [val]

theorem ata : (Aᵀ ⊗ₖ A).permanent = 430137600 := by
  rw [A_T]
  change (tensors cv cv ⊗ₖ gm uv).permanent = _
  rw [from_report cv cv uv _ small_two]
  norm_num [val]

theorem ab : (A ⊗ₖ B).permanent = 1012180975876915200 := by
  change (tensors uv uv ⊗ₖ gm bv).permanent = _
  rw [from_report uv uv bv _ cross_one]
  norm_num [val]

theorem atb : (Aᵀ ⊗ₖ B).permanent = 1012181006333952000 := by
  rw [A_T]
  change (tensors cv cv ⊗ₖ gm bv).permanent = _
  rw [from_report cv cv bv _ cross_two]
  norm_num [val]

theorem tb : (T ⊗ₖ B).permanent = 441700598292480 - 298598400 * I := by
  rw [T,B,from_report mv nv bv _ cross_mix]
  norm_num [val,sub_eq_add_neg]

theorem vre (i : Fin 6) : (∑ d, val (bv i d)).re ≠ 0 := by
  rw [Fin.sum_univ_two]
  rcases (by decide : ∀ k : Fin 6, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [bv,u,v,w,x,bin,o,zed,val]

theorem vec_nz (i : Fin 6) : ∑ d, val (bv i d) ≠ 0 :=
  fun h => vre i (by rw [h];rfl)

theorem bar_nz (i : Fin 6) : ∑ d, val (reflRows bv i d) ≠ 0 := by
  simp only [reflRows,val_bar,Complex.star_def,←_root_.map_sum]
  exact (map_ne_zero _).mpr (vec_nz i)

theorem bb : ∃ x : ℝ, 0 < x ∧ (B ⊗ₖ B).permanent = x :=
  self_pos bv bv vec_nz vec_nz

theorem btb : ∃ x : ℝ, 0 < x ∧ (Bᵀ ⊗ₖ B).permanent = x := by
  rw [B,←gm_refl]
  exact self_pos _ _ bar_nz vec_nz

theorem bpos : ∃ x : ℝ, 0 < x ∧ B.permanent = x := by
  have e : B = paired (fun i d => val (bv i d)) (conjugate (fun i d => val (bv i d))) := rfl
  rw [e]
  exact positive _ vec_nz

theorem t_real (i j : Fin 3) : ∃ r : ℝ, 0 ≤ r ∧ T i j = r := by
  refine ⟨(T i j).re,?_⟩
  have e : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases e i with rfl|rfl|rfl <;> rcases e j with rfl|rfl|rfl <;>
    norm_num [T,tensors,Fin.sum_univ_two,mv,nv,u,v,w,bin,val,o,zed]
end Orbit
