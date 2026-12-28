module
public import N.Shift
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace Lines
open Set Module Submodule
open scoped Classical

abbrev Axis (d : ℕ) := Option (Fin d)
abbrev Pt (d : ℕ) (K : Type) := Axis d → K
abbrev Powers (d : ℕ) := Axis d → ℕ
variable {K : Type} [Field K] {d n m : ℕ}

def weight (k : Powers d) := ∑ i, k i
def mono (K : Type) [Field K] (k : Powers d) : Pt d K → K :=
  fun p => ∏ i, p i ^ k i
def low (n : ℕ) (f : Pt d K → K) :=
  f ∈ span K ((mono K) '' {k : Powers d | weight k ≤ n})

theorem basic {k : Powers d} (h : weight k ≤ n) : low n (mono K k) :=
  subset_span (mem_image_of_mem _ h)

theorem mono_mul (a b : Powers d) :
    mono K a * mono K b = mono K (a+b) := by
  ext x
  simp [mono,pow_add,Finset.prod_mul_distrib]

theorem low_mul {f g : Pt d K → K} (a : low n f) (b : low m g) : low (n+m) (f*g) := by
  unfold low at *
  induction a using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    induction b using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj,rfl⟩ := hy
      rw [mono_mul]
      apply basic
      rw [show weight (i+j) = weight i + weight j by simp [weight,Finset.sum_add_distrib]]
      exact Nat.add_le_add hi hj
    | zero => simp
    | add u v _ _ p q => rw [mul_add]; exact add_mem p q
    | smul r u _ p => rw [mul_smul_comm]; exact smul_mem _ _ p
  | zero => simp
  | add u v _ _ p q => rw [add_mul]; exact add_mem p q
  | smul r u _ p => rw [smul_mul_assoc]; exact smul_mem _ _ p

theorem low_one : low n (1 : Pt d K → K) := by
  rw [show (1 : Pt d K → K) = mono K 0 by ext; simp [mono]]
  exact basic (by simp [weight])

theorem low_pow {f : Pt d K → K} (a : low n f) (t : ℕ) : low (n*t) (f^t) := by
  induction t with
  | zero => rw [pow_zero]; exact low_one
  | succ t ih => rw [pow_succ,Nat.mul_succ]; exact low_mul ih a

theorem coord (i : Axis d) : low 1 (fun p : Pt d K => p i) := by
  let w : Powers d := Pi.single i 1
  have g : mono K w = fun p : Pt d K => p i := by
    ext p
    simp [mono,w,Pi.single_apply]
  rw [←g]
  apply basic
  simp [weight,w,Pi.single_apply]

def form (i : Fin d) (a b : K) : Pt d K → K := fun p => p (some i) - a*p none - b

theorem low_form (i : Fin d) (a b : K) : low 1 (form i a b) := by
  have g := coord (K := K) (some i)
  have e := coord (K := K) (d := d) none
  have c := low_one (K := K) (n := 1) (d := d)
  unfold low at *
  rw [show form i a b = (fun p => p (some i)) - a • (fun p => p none) -
    b • (1 : Pt d K → K) by ext; simp [form]]
  exact sub_mem (sub_mem g (smul_mem _ _ e)) (smul_mem _ _ c)
