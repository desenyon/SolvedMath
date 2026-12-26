module
public import K.Classical
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {m : ℕ}
abbrev Map (n : ℕ) := Sq n →ₗ[ℂ] Sq n

def row (H : Map 6) (i : Fin 6) := 1 - ∑ a, coeff H a a i i
def col (H : Map 6) (a : Fin 6) := 1 - ∑ i, coeff H a a i i

structure Fits (H : Map 6) : Prop where
  pos : Positive H
  good : Hered H
  rows : ∀ i j, i ≠ j → ∑ a, coeff H a a i j = 0
  cols : ∀ a b, a ≠ b → ∑ i, coeff H a b i i = 0
  rlo : ∀ i, 0 ≤ row H i
  budget : ∑ i, row H i ≤ 3
  clo : ∀ a, 0 ≤ col H a

theorem deficits (H : Map 6) : ∑ i, row H i = ∑ a, col H a := by
  simp only [row,col,sum_sub_distrib]
  rw [sum_comm (f:=fun i a => coeff H a a i i)]

def fill (m : ℕ) (H : Map 6) : Sq (m+6) := of fun i a =>
  Fin.addCases (m:=m) (n:=6)
   (fun _ => Fin.addCases (m:=m) (n:=6)
     (fun _ => (1 - (∑ j, row H j) / m) / m)
     (fun b => col H b / m) a)
   (fun j => Fin.addCases (m:=m) (n:=6) (fun _ => row H j / m) (fun _ => 0) a) i

abbrev aux (a : Fin m) : Fin (m+6) := a.castAdd 6
abbrev orig (m : ℕ) (i : Fin 6) := i.natAdd m

theorem apart (i : Fin m) (a : Fin 6) : aux i ≠ orig m a := by
  intro h
  have e := congrArg Fin.val h
  change i.val = m + a.val at e
  omega

@[simp] theorem fill_ll (H : Map 6) (i a : Fin m) :
    fill m H (aux i) (aux a) = (1 - (∑ j, row H j) / m) / m := by simp [fill,aux]
@[simp] theorem fill_lr (H : Map 6) (i : Fin m) (a : Fin 6) :
    fill m H (aux i) (orig m a) = col H a / m := by simp [fill,aux,orig]
@[simp] theorem fill_rl (H : Map 6) (i : Fin 6) (a : Fin m) :
    fill m H (orig m i) (aux a) = row H i / m := by simp [fill,aux,orig]
@[simp] theorem fill_rr (H : Map 6) (m : ℕ) (i a : Fin 6) :
    fill m H (orig m i) (orig m a) = 0 := by simp [fill,orig]

theorem fill_nonneg {H : Map 6} (h : Fits H) (hm : 3 ≤ m) :
    ∀ i a, 0 ≤ fill m H i a := by
  have hp : (0:ℂ) < m := by exact_mod_cast (show 0 < m by omega)
  intro i a
  refine Fin.addCases (m:=m) ?_ ?_ i <;> intro j <;>
    refine Fin.addCases (m:=m) ?_ ?_ a <;> intro b
  · rw [fill_ll]
    apply div_nonneg _ hp.le
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact h.budget.trans (by exact_mod_cast hm)
  · rw [fill_lr]; exact div_nonneg (h.clo _) hp.le
  · rw [fill_rl]; exact div_nonneg (h.rlo _) hp.le
  · rw [fill_rr]
end Slice
