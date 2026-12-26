module
public import K.Table
public import K.Differential
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {n : ℕ}

def liftRows (n : ℕ) : Rect (n+1) n :=
  of fun i j => if i = j.succ then 1 else 0
def pad (H : Hom n) : Hom (n+1) := compMap H (liftRows n) (liftRows n)

@[simp] theorem lift_head (n : ℕ) (i : Fin n) : liftRows n 0 i = 0 := by
  simp [liftRows,Ne.symm (Fin.succ_ne_zero i)]
@[simp] theorem lift_tail (i j : Fin n) : liftRows n i.succ j = if i = j then 1 else 0 := by
  simp [liftRows]

@[simp] theorem pa (H : Hom n) (b i j : Fin (n+1)) : coeff (pad H) 0 b i j = 0 := by
  rw [pad,comp_coef]; simp [bars]
@[simp] theorem pb (H : Hom n) (a i j : Fin (n+1)) : coeff (pad H) a 0 i j = 0 := by
  rw [pad,comp_coef]; simp [bars]
@[simp] theorem pi0 (H : Hom n) (a b j : Fin (n+1)) : coeff (pad H) a b 0 j = 0 := by
  rw [pad,comp_coef]; simp [bars]
@[simp] theorem pj (H : Hom n) (a b i : Fin (n+1)) : coeff (pad H) a b i 0 = 0 := by
  rw [pad,comp_coef]; simp [bars]
@[simp] theorem ps (H : Hom n) (a b i j : Fin n) :
    coeff (pad H) a.succ b.succ i.succ j.succ = coeff H a b i j := by
  rw [pad,comp_coef]; simp [bars,ite_mul,apply_ite]

def plus (v : Fin n → ℂ) : Fin (n+1) → ℂ := Fin.cons 1 v
@[simp] theorem plus0 (v : Fin n → ℂ) : plus v 0 = 1 := by simp [plus]
@[simp] theorem pluss (v : Fin n → ℂ) (i : Fin n) : plus v i.succ = v i := by simp [plus]
def op (v : Fin n → ℂ) : Hom n := sand (diagonal v)
theorem op_entry (v : Fin n → ℂ) (a b i j : Fin n) :
    coeff (op v) a b i j = if i = a ∧ j = b then v a * star (v b) else 0 := by
  change (diagonal v * single a b (1:ℂ) * (diagonal v)ᴴ) i j = _
  rw [sand_single]
  by_cases x : i = a <;> by_cases y : j = b <;> simp [x,y]

def W (H : Hom n) (v : Fin n → ℂ) (x : ℂ) : Tensor ℂ n := curve (coeff H) (coeff (op v)) x

def cut (T : Tensor ℂ n) (k : Fin n) : Tensor ℂ n :=
  fun a b i j => if j = k then 0 else T a b i j

theorem trim (T D : Tensor ℂ n) (k : Fin n) (hD : ∀ a i j, j ≠ k → D a k i j = 0) :
    gamma (place (cut T k) D k) = gamma (place T D k) := by
  unfold gamma
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => ?_
  by_cases e : τ (σ.symm k) = k
  · congr 1
    apply prod_congr rfl
    intro a _
    by_cases h : σ a = k
    · simp [place,h]
    · have h' : τ a ≠ k := fun he => h (by
        rw [τ.injective (he.trans e.symm),Equiv.apply_symm_apply])
      simp [place,h,h',cut]
  · rw [prod_eq_zero (mem_univ (σ.symm k)),prod_eq_zero (mem_univ (σ.symm k))]
    all_goals simp [place,hD _ _ _ e]

theorem jumped (H : Hom n) (v : Fin n → ℂ) (x : ℂ) (k : Fin n) :
    (fun a b i j : Fin n => W (pad H) (plus v) x a.succ (jump k.succ b)
        (jump 0 i) (jump k.succ j)) =
    place (cut (W H v x) k) (fun a b i j => if i = a ∧ j = b then x*v a else 0) k := by
  funext a b i j
  by_cases u : b = k <;> by_cases w : j = k <;>
    simp [W,curve,place,cut,jump,Equiv.swap_apply_def,op_entry,u,w,Ne.symm (Fin.succ_ne_zero b)]

theorem short (H : Hom n) (v : Fin n → ℂ) (x : ℂ) (k : Fin n) :
    star (v k) * gamma (fun a b i j : Fin n =>
      W (pad H) (plus v) x a.succ (jump k.succ b) (jump 0 i) (jump k.succ j)) =
    x * gamma (place (W H v x) (coeff (op v)) k) := by
  rw [jumped,trim,←one_column,←one_column]
  case hD => intro a i j hj; simp [hj]
  congr 1
  funext a b i j
  by_cases e : b = k
  · subst b; simp only [place,op_entry,ite_true]; split <;> ring
  · simp [place,e]
end Shift
