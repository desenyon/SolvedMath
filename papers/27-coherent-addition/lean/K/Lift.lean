module
public import K.Recurrence
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
def corner (s : ℂ) : (m : ℕ) → Hom (4+m)
  | 0 => base s
  | m+1 => pad (corner s m)
def mask : (m : ℕ) → Fin (4+m) → ℂ
  | 0 => fun i => (mark i:ℂ)
  | m+1 => plus (mask m)

theorem op_zero : op (mask 0) = sand Q := by
  have e : diagonal (mask 0) = Q := by
    ext i j
    by_cases h : i=j <;> simp [Q,qz,h,mask]
  rw [op,e]

theorem corner_good {s : ℂ} (hs : 0 ≤ s) (m : ℕ) : Hered (corner s m) := by
  induction m with
  | zero => exact base_good hs
  | succ m h => exact hereditary h _ _

theorem corner_pos {s : ℂ} (hs : 0 ≤ s) (m : ℕ) : Positive (corner s m) := by
  induction m with
  | zero => exact base_pos hs
  | succ m h => exact pos_comp h _ _

def constTerm (s : ℂ) := 184 + 2*s^2
def linTerm (s : ℂ) := -40 + 12*s - 2*s^2
def topTerm (s : ℂ) := 2 + s^2
def closed (m : ℕ) (s x : ℂ) :=
  (m.factorial:ℂ) * x^m * (constTerm s + (m+1:ℂ)*x*linTerm s +
    (m+1:ℂ)*(m+2:ℂ)*x^2*topTerm s)

theorem closed_diff (m : ℕ) (s x : ℂ) :
    ∃ d, HasDerivAt (closed m s) d x ∧ x * (closed m s x + x*d) = closed (m+1) s x := by
  have dh := (((hasDerivAt_id' x).fun_pow m).const_mul (m.factorial:ℂ)).fun_mul
    (((((hasDerivAt_id' x).const_mul (m+1:ℂ)).mul_const (linTerm s)).const_add
      (constTerm s)).add ((((hasDerivAt_id' x).fun_pow 2).const_mul
        ((m+1:ℂ)*(m+2:ℂ))).mul_const (topTerm s)))
  refine ⟨_, dh, ?_⟩
  simp only [Pi.add_apply,closed,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_one, Nat.reduceSub,pow_one]
  cases m with
  | zero => norm_num; ring_nf; simp
  | succ m =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem lift_eval (m : ℕ) (s x : ℂ) :
    gamma (W (corner s m) (mask m) x) = closed m s x := by
  induction m generalizing x with
  | zero =>
    rw [mask]
    have h := op_zero
    rw [mask] at h
    rw [W,h,corner]
    change gamma (family (coeff (base s)) (coeff (sand Q)) x) = _
    rw [formula]
    norm_num [closed,constTerm,linTerm,topTerm,value]
    ring
  | succ m h =>
    obtain ⟨d,hd,he⟩ := closed_diff m s x
    have eq := funext h
    rw [corner,mask,increase _ _ _ d, h,he]
    rw [eq]
    exact hd
end Shift
