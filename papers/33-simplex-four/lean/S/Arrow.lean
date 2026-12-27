module
public import S.Spectral

@[expose] public section
noncomputable section
namespace Four
open Real Set Matrix Finset

def edge (p t : ℝ) := √p * √(1-t) * √t

theorem edge_sq {p : ℝ} (hp : 0 ≤ p) (t : UnitSeg) :
    edge p t ^2 = p*(1-t)*t := by
  rw [edge,mul_pow,mul_pow,sq_sqrt hp,sq_sqrt (sub_nonneg.mpr t.property.2),
    sq_sqrt t.property.1]

theorem edge_bounds {p : ℝ} (hp : 0 ≤ p) (t : UnitSeg) (x y : ℝ) :
    p*(1-(t:ℝ))*x^2 + 2*edge p t*x*y + (t:ℝ)*y^2 ∈ Icc (0:ℝ) (p*x^2+y^2) := by
  have h1 := sq_nonneg (√p*√(1-(t:ℝ))*x+√(t:ℝ)*y)
  have h2 := sq_nonneg (√p*√(t:ℝ)*x-√(1-(t:ℝ))*y)
  rw [add_sq,mul_pow,mul_pow,mul_pow,sq_sqrt hp,sq_sqrt t.property.1,
    sq_sqrt (sub_nonneg.mpr t.property.2)] at h1
  rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_sqrt hp,sq_sqrt t.property.1,
    sq_sqrt (sub_nonneg.mpr t.property.2)] at h2
  unfold edge
  constructor <;> linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (t : ι → UnitSeg)

def arrow : Matrix (Option ι) (Option ι) ℝ := Matrix.of fun i j =>
  match i,j with
  | none, none => ∑ l, p l * (1-(t l:ℝ))
  | none, some l | some l, none => edge (p l) (t l)
  | some l, some m => if l=m then (t l:ℝ) else 0

theorem arrow_sym : (arrow p t).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [arrow]
  split_ifs <;> grind

theorem arrow_zero (x : Option ι → ℝ) :
    (arrow p t *ᵥ x) none =
      ∑ i, (p i*(1-(t i:ℝ))*x none + edge (p i) (t i)*x (some i)) := by
  rw [mulVec,dotProduct,Fintype.sum_option]
  simp [arrow,sum_add_distrib,sum_mul]

theorem arrow_at (x : Option ι → ℝ) (i : ι) :
    (arrow p t *ᵥ x) (some i) = edge (p i) (t i)*x none + (t i:ℝ)*x (some i) := by
  rw [mulVec,dotProduct,Fintype.sum_option]
  simp [arrow,ite_mul]

theorem arrow_bound (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (x : Option ι → ℝ) :
    x ⬝ᵥ arrow p t *ᵥ x ∈ Icc (0:ℝ) (x ⬝ᵥ x) := by
  have h (i) := edge_bounds (hp i) (t i) (x none) (x (some i))
  have e : x ⬝ᵥ arrow p t *ᵥ x = ∑ i,
      (p i*(1-(t i:ℝ))*x none^2+2*edge (p i) (t i)*x none*x (some i)+(t i:ℝ)*x (some i)^2) := by
    rw [dotProduct,Fintype.sum_option,arrow_zero,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [arrow_at]
    ring
  have f : x ⬝ᵥ x = ∑ i, (p i*x none^2+x (some i)^2) := by
    rw [dotProduct,Fintype.sum_option,sum_add_distrib,←sum_mul,hs]
    simp [sq]
  rw [e,f]
  exact ⟨sum_nonneg (fun i _ => (h i).1),sum_le_sum (fun i _ => (h i).2)⟩
end Four
