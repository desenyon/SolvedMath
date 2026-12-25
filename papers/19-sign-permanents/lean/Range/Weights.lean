module
public import Range.Algebra
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace SignRange

def rook : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0,f,h => f h
  | 1,f,h => f h
  | m+2,f,h => rook (m+1) f h - 2*rook m f (h-1)

def both (a b : ℕ) (f : ℕ → ℤ) (h : ℕ) := rook a (rook b f) h

theorem left_two (a b : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    both (a+2) b f h = both (a+1) b f h - 2*both a b f (h-1) := by
  rw [both,rook,both,both]

theorem right_two (a b : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    both a (b+2) f h = both a (b+1) f h - 2*both a b f (h-1) := by
  induction a using Nat.strong_induction_on generalizing h with
  | h a ih =>
    match a with
    | 0 => simp [both,rook]
    | 1 => simp [both,rook]
    | n+2 =>
      rw [left_two,ih (n+1) (by omega),ih n (by omega),left_two,left_two]
      ring

def cross (a b : ℕ) (f : ℕ → ℤ) (h : ℕ) :=
  both a (b+1) f h - both (a+1) b f h

theorem cassini (a b : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    cross a (b+a+1) f h = -(2^(a+1))*rook b f (h-(a+1)) := by
  induction a generalizing h with
  | zero =>
    rw [cross,both,both,rook,rook,rook]
    ring
  | succ a ih =>
    have step (d : ℕ) : cross (a+1) (d+1) f h = 2 * cross a d f (h-1) := by
      rw [cross,cross,right_two,left_two]
      ring
    rw [← Nat.add_assoc b a 1,step,ih,show h-1-(a+1)=h-(a+1+1) by omega]
    ring

def fac (n : ℕ) : ℤ := n.factorial
def weight (L h j : ℕ) : ℤ := 2^(2*j+1)*rook (2*L-4*j-3) fac (h-(2*j+1))

theorem adjacent (L h j : ℕ) (hj : 2*j+2≤L) :
    both (2*j) (2*(L-j)) fac h - both (2*(j+1)) (2*(L-(j+1))) fac h =
    -weight L h j := by
  let b := 2*L-4*j-3
  let t := b+2*j+1
  have e : 2*(L-j)=t+2 := by unfold t b; omega
  have e' : 2*(L-(j+1))=t := by unfold t b; omega
  rw [e,e',Nat.mul_add,Nat.mul_one,right_two,left_two,sub_sub_sub_cancel_right]
  change cross (2*j) (b+2*j+1) fac h = _
  rw [cassini,weight,neg_mul]

theorem fac_pos (h : ℕ) : 0 < fac h := by
  unfold fac
  exact_mod_cast Nat.factorial_pos _

theorem fac_step (h : ℕ) (hp : 0<h) : fac h = h * fac (h-1) := by
  obtain _|h := h
  · omega
  simp [fac,Nat.factorial_succ]

theorem rook_est (m h : ℕ) (hm : 4*m+1≤h) :
    fac h - 2*m*fac (h-1) ≤ rook m fac h ∧
    rook m fac h ≤ fac h ∧ fac h ≤ 2*rook m fac h := by
  induction m using Nat.strong_induction_on generalizing h with
  | h m ih =>
    have hp := fac_pos h
    have hq := fac_pos (h-1)
    have hh : 4*(m:ℤ)*fac (h-1) ≤ fac h := by
      rw [fac_step h (by omega)]
      exact mul_le_mul_of_nonneg_right (by omega) hq.le
    match m with
    | 0 => rw [rook]; norm_num; omega
    | 1 => rw [rook]; norm_num; omega
    | k+2 =>
      have ht := ih (k+1) (by omega) h (by omega)
      have hs := ih k (by omega) (h-1) (by omega)
      rw [rook]
      push_cast at *
      constructor
      · linarith
      constructor <;> linarith

end SignRange
