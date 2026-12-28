module
public import J.Sig

@[expose] public section
noncomputable section
namespace Web
open Matrix Finset Real

abbrev V := ℝ × ℝ
def dot (x y : V) := x.1*y.1 + x.2*y.2
def scale (r : ℝ) (x : V) : V := (r*x.1,r*x.2)

theorem ds (r s : ℝ) (x y : V) :
    dot (scale r x) (scale s y) = r*s*dot x y := by simp [dot,scale]; ring

theorem dot_flip (x y : V) : dot x y = dot y x := by unfold dot; ring

theorem ds_self {x : V} {t : ℝ} (hx : dot x x = 1) (ht : 0 ≤ t) :
    dot (scale (√t) x) (scale (√t) x) = t := by rw [ds,hx,mul_one,mul_self_sqrt ht]

theorem dot_le (x y : V) : dot x y ^ 2 ≤ dot x x * dot y y := by
  unfold dot
  nlinarith [sq_nonneg (x.1*y.2-x.2*y.1)]

variable {ι : Type} (X : ι → V)
def gram : Mat ι := Matrix.of fun i j => 1 - dot (X i) (X j)

theorem gram_sym : (gram X).IsHermitian := by
  ext i j
  simp [gram,dot_flip (X j) (X i)]

variable [Fintype ι]

theorem rank_three : (gram X).rank ≤ 3 := by
  let U : Matrix ι (Fin 3) ℝ := Matrix.of fun i => ![1,-(X i).1,-(X i).2]
  let T : Matrix (Fin 3) ι ℝ := Matrix.of fun j i => ![1,(X i).1,(X i).2] j
  have he : gram X = U * T := by
    ext i j
    simp [gram,U,T,Matrix.mul_apply,Fin.sum_univ_succ,dot]
    ring
  rw [he]
  exact (rank_mul_le_left U T).trans (by simpa using rank_le_card_width U)

theorem gram_plane : Plane (gram X) := by
  let u : ι → ℝ := fun _ => 1
  let a := fun i => (X i).1
  let b := fun i => (X i).2
  have he : gram X = vecMulVec u u - vecMulVec a a - vecMulVec b b := by
    ext i j; simp [gram,vecMulVec,u,a,b,dot]; ring
  refine ⟨u,fun v hv => ?_⟩
  have qq (x : ι → ℝ) : v ⬝ᵥ vecMulVec x x *ᵥ v = (x ⬝ᵥ v)^2 := by
    have ee : vecMulVec x x *ᵥ v = (x ⬝ᵥ v) • x := by
      rw [vecMulVec_mulVec]
      ext i
      change x i * (x ⬝ᵥ v) = (x ⬝ᵥ v)*x i
      exact mul_comm _ _
    rw [ee,dotProduct_smul,smul_eq_mul,dotProduct_comm v x,sq]
  rw [he,sub_mulVec,sub_mulVec,dotProduct_sub,dotProduct_sub,qq,qq,qq,hv]
  nlinarith [sq_nonneg (a ⬝ᵥ v),sq_nonneg (b ⬝ᵥ v)]

theorem disk [DecidableEq ι] (h : ∀ i, dot (X i) (X i) < 1) :
    Lorentz (gram X) := by
  refine ⟨fun i j => ?_,gram_sym X, plane_spectral (gram_sym X) (gram_plane X)⟩
  change 0 < 1-dot (X i) (X j)
  have h1 := h i
  have h2 := h j
  unfold dot at *
  nlinarith [sq_nonneg ((X i).1-(X j).1),sq_nonneg ((X i).2-(X j).2)]
