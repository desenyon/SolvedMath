module
public import S.Hull
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
namespace Four
open Real Set Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem resolve_basis (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (i : ι) (w : ι → ℝ) :
    ∑ j, B j i * ((B j).ofLp ⬝ᵥ w) = w i := by
  have he := B.sum_inner_mul_inner (WithLp.toLp 2 w) (WithLp.toLp 2 (Pi.single i (1:ℝ)))
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    single_dotProduct,one_mul] at he
  simpa only [mul_comm] using he

theorem resolvent_mem (M : Matrix ι ι ℝ) (h : M.IsHermitian)
    (hp : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x ∈ Icc (0:ℝ) (x ⬝ᵥ x))
    (i : ι) (w : U → ι → ℝ)
    (hw : ∀ u : U, w u - (u:ℝ) • (M *ᵥ w u) = Pi.single i (1:ℝ)) :
    (fun u => w u i) ∈ hull K := by
  let B := h.eigenvectorBasis
  have hv (j : ι) : h.eigenvalues j ∈ UnitSeg := by
    have hn : (B j).ofLp ⬝ᵥ (B j).ofLp = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,ite_true]
        using B.inner_eq_ite j j
    have ht := hp (B j).ofLp
    rw [h.mulVec_eigenvectorBasis, dotProduct_smul, hn,smul_eq_mul,mul_one] at ht
    exact ht
  let t := fun j => (⟨h.eigenvalues j,hv j⟩ : UnitSeg)
  have eh (j : ι) (u : U) : (B j).ofLp ⬝ᵥ w u = B j i * K (t j) u := by
    have e := congrArg (fun z => (B j).ofLp ⬝ᵥ z) (hw u)
    change (B j).ofLp ⬝ᵥ (w u - (u:ℝ) • (M *ᵥ w u)) =
      (B j).ofLp ⬝ᵥ Pi.single i (1:ℝ) at e
    rw [dotProduct_sub,dotProduct_smul,dotProduct_mulVec,←mulVec_transpose,
      h.isSymm.eq,h.mulVec_eigenvectorBasis,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      dotProduct_single,mul_one] at e
    rw [K,←div_eq_mul_inv,eq_div_iff (small_pos (hv j) u.property).ne']
    change _ * (1-h.eigenvalues j*(u:ℝ)) = _
    linear_combination e
  have hw1 : ∑ j, (B j i)^2 = 1 := by
    simpa [dotProduct_single,sq] using resolve_basis B i (Pi.single i (1:ℝ))
  have he : (fun u => w u i) = ∑ j, (B j i)^2 • K (t j) := by
    funext u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    conv_lhs => rw [←resolve_basis B i (w u)]
    refine sum_congr rfl fun j _ => ?_
    rw [eh];ring
  rw [he]
  exact (hull_convex K).sum_mem (fun _ _ => sq_nonneg _) hw1 (fun j _ => hull_pt K (t j))
end Four
