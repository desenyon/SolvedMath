module
public import S.Arrow
@[expose] public section
noncomputable section
namespace Four
open Real Set Matrix Finset
variable {ι : Type} [Fintype ι]

def solution (p : ι → ℝ) (t : ι → UnitSeg) (u : U) : Option ι → ℝ
  | none => 1
  | some i => u * edge (p i) (t i) / (1-(t i:ℝ)*u)

theorem arrow_res [DecidableEq ι] (p : ι → ℝ) (t : ι → UnitSeg)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (u : U) :
    solution p t u - (u:ℝ) • (arrow p t *ᵥ solution p t u) =
      (∑ i, p i*H (t i) u) • (Pi.single none (1:ℝ) : Option ι → ℝ) := by
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  cases i with
  | none =>
    rw [arrow_zero,Pi.single_eq_same,mul_one,mul_sum]
    change 1-_ = _
    conv_lhs => lhs; rw [←hs]
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [solution,H]
    have := small_pos (t i).property u.property
    rw [mul_comm (t i:ℝ) (u:ℝ)] at this ⊢
    field_simp [this.ne']
    linear_combination -(u:ℝ)^2*edge_sq (hp i) (t i)
  | some i =>
    rw [arrow_at,Pi.single_eq_of_ne (by simp),mul_zero]
    simp only [solution]
    have := small_pos (t i).property u.property
    rw [mul_comm (t i:ℝ) (u:ℝ)] at this ⊢
    field_simp [this.ne']
    ring

theorem finite_inverse (p : ι → ℝ) (t : ι → UnitSeg)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (fun u => (∑ i, p i * H (t i) u)⁻¹) ∈ hull K := by
  classical
  let C := fun u => ∑ i, p i * H (t i) u
  have he : C = ∑ i, p i • H (t i) := by
    funext u
    simp only [C,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hc : C ∈ hull H := by
    rw [he]
    exact (hull_convex H).sum_mem (fun i _ => hp i) hs (fun i _ => hull_pt H (t i))
  let w := fun u => (C u)⁻¹ • solution p t u
  have hw (u : U) : w u - (u:ℝ) • (arrow p t *ᵥ w u) = Pi.single none (1:ℝ) := by
    have hn : C u ≠ 0 := by linarith [h_lower hc u]
    unfold w
    rw [mulVec_smul,smul_comm (u:ℝ),←smul_sub,arrow_res p t hp hs]
    exact inv_smul_smul₀ hn _
  have ha := resolvent_mem (arrow p t) (arrow_sym p t) (arrow_bound p t hp hs) none w hw
  simpa only [w,C,Pi.smul_apply,smul_eq_mul,solution,mul_one] using ha

theorem inverse_mem {f : U → ℝ} (hf : f ∈ hull H) : (fun u => (f u)⁻¹) ∈ hull K := by
  refine extend_inv ?_ hf
  intro g hg
  obtain ⟨ι,inst,p,z,hp,hs,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hg
  choose t ht using hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←ht]
  exact finite_inverse p t hp hs
end Four
