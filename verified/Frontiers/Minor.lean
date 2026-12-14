import Frontiers.Principal
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Principal determinant identities for actual Schur updates. The
indices stay in the original type. Only the active set changes. -/
noncomputable section
namespace Ice
open Matrix Finset Real
variable {V : Type} [DecidableEq V]

def minor (A : Matrix V V ℝ) (S : Finset V) : ℝ :=
  (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).det

@[simp] lemma minor_empty (A : Matrix V V ℝ) : minor A ∅ = 1 := by
  unfold minor;exact det_isEmpty
@[simp] lemma minor_singleton (A : Matrix V V ℝ) (i : V) : minor A {i} = A i i := by
  unfold minor;rw [det_unique,submatrix_apply]
  have z : (default : ↥({i} : Finset V)).val = i := mem_singleton.mp (Subtype.prop _)
  rw [z]

def update (M : Matrix V V ℝ) (i : V) : Matrix V V ℝ :=
  Matrix.of fun j k => M j k - M j i * M i k / M i i

def insertEquiv (S : Finset V) (i : V) (hi : i ∉ S) :
    Unit ⊕ ↥S ≃ ↥(insert i S) :=
  Equiv.ofBijective (Sum.elim (fun _ => ⟨i,mem_insert_self ..⟩)
    (fun t : S => ⟨t.val,mem_insert_of_mem t.property⟩)) (by
    constructor
    · rintro (_|j) (_|k) h
      · simp
      · have h1 : i = k.val := congrArg (fun x : ↥(insert i S) => x.val) h
        exact False.elim (hi (h1.symm ▸ k.property))
      · have h1 : j.val = i := congrArg (fun x : ↥(insert i S) => x.val) h
        exact False.elim (hi (h1 ▸ j.property))
      · have h1 : j.val = k.val := congrArg (fun x : ↥(insert i S) => x.val) h
        exact congrArg Sum.inr (Subtype.ext h1)
    rintro ⟨j,hj⟩
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨Sum.inl (),rfl⟩
    exact ⟨Sum.inr ⟨j,h⟩,rfl⟩)

theorem minor_step (M : Matrix V V ℝ) (S : Finset V) (i : V) (hi : i ∉ S)
    (p : 0 < M i i) :
    minor M (insert i S) = M i i * minor (update M i) S := by
  let B : Matrix Unit S ℝ := Matrix.of fun _ j => M i j / M i i
  let C : Matrix S Unit ℝ := Matrix.of fun j _ => M j i
  let D := M.submatrix (fun j : S => j.val) (fun j : S => j.val)
  let t : Unit ⊕ ↥S → ℝ := Sum.elim (fun _ => M i i) (fun _ => 1)
  let F := fromBlocks (1 : Matrix Unit Unit ℝ) B C D
  let e := insertEquiv S i hi
  let A := M.submatrix (fun j : ↥(insert i S) => j.val) (fun j : ↥(insert i S) => j.val)
  have eq : A.submatrix e e = Matrix.of (fun a b => t a * F a b) := by
    ext a b
    cases a <;> cases b <;>
      simp [A,e,insertEquiv,t,F,B,C,D,mul_div_cancel₀ _ p.ne']
  have tail : D - C * B =
      (update M i).submatrix (fun j : S => j.val) (fun j : S => j.val) := by
    ext j k
    simp [D,C,B,Matrix.mul_apply,update,mul_div_assoc]
  change A.det = _
  rw [← det_submatrix_equiv_self e,eq,det_mul_column,Fintype.prod_sum_type]
  unfold F
  rw [det_fromBlocks_one₁₁,tail]
  simp [minor,t]

/-- Every active minor is the quotient of two original principal minors.
Taking the singleton minor forces positivity of the very next pivot. -/
def Reduced (A M : Matrix V V ℝ) (S : Finset V) :=
  ∀ R : Finset V, Disjoint S R → minor A (S ∪ R) = minor A S * minor M R

lemma initial (A : Matrix V V ℝ) : Reduced A A ∅ := by
  intro R _;simp

variable {A M : Matrix V V ℝ} {S : Finset V} {i : V}
lemma Reduced.pivot_eq (h : Reduced A M S) (hi : i ∉ S) :
    minor A (insert i S) = minor A S * M i i := by
  simpa [show S ∪ {i} = insert i S by ext;simp [or_comm]] using h {i} (by simp [hi])

lemma Reduced.advance (h : Reduced A M S) (hi : i ∉ S) (hp : 0 < M i i) :
    Reduced A (update M i) (insert i S) := by
  intro R hr
  obtain ⟨hn,d⟩ := disjoint_insert_left.mp hr
  rw [show insert i S ∪ R = S ∪ insert i R by ext;simp [or_assoc,or_left_comm,or_comm],
    h _ (disjoint_insert_right.mpr ⟨hi,d⟩),minor_step M R i hn hp,h.pivot_eq hi,mul_assoc]
end Ice
