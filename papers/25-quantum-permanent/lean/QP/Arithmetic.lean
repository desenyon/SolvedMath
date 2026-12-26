module
public import QP.Gamma
@[expose] public section
namespace QP
open Finset Equiv
def total : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + total (n:=n) (fun j => f j.succ)

def drop (b : Fin (n+1)) (i : Fin n) : Fin (n+1) := if i.succ = b then 0 else i.succ

def pm (b : Fin (n+1)) : ℤ := if b.val = 0 then 1 else -1

def evalT : {n : ℕ} → Tensor ℤ n → ℤ
  | 0, _ => 1
  | n+1, A =>
     total fun b => total fun i => total fun j =>
       let v := A 0 b i j
       if v = 0 then 0 else pm b * pm i * pm j * v *
         evalT (n:=n) (fun a r s t => A a.succ (drop b r) (drop i s) (drop j t))

theorem total_cast {n : ℕ} (f : Fin n → ℤ) :
    (total f : ℂ) = ∑ i, (f i : ℂ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Int.cast_add,ih,Fin.sum_univ_succ]

theorem evalT_eq {n : ℕ} (A : Tensor ℤ n) :
    gamma (fun a b i j => (A a b i j : ℂ)) = (evalT A : ℂ) := by
  induction n with
  | zero => simp [gamma_zero,evalT]
  | succ n ih =>
    have hd (b : Fin (n+1)) (i : Fin n) : jump b i = drop b i := by
      simp [jump,swap_apply_def,drop]
    have hp (b : Fin (n+1)) : (pm b : ℂ) = eps b := by
      simp [pm,eps,Fin.val_eq_zero_iff]
    rw [gamma_step,evalT,total_cast]
    refine sum_congr rfl fun b _ => ?_
    rw [total_cast]
    refine sum_congr rfl fun i _ => ?_
    rw [total_cast]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    split
    · rename_i h; simp [h]
    · simp only [hd,Int.cast_mul,hp]
      rw [← ih]
end QP
