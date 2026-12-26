module
public import N.Pairing
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset Equiv Equiv.Perm
variable {n : ℕ}
def cut (b : Fin (n+1)) (i : Fin n) := if i.succ = b then 0 else i.succ
def shorten (b : Fin (n+1)) (A : Sq (Fin (n+1))) := A.submatrix (cut b) (cut b)
def tail (b : Fin (n+1)) (T : Fin (n+1) → Sq (Fin (n+1))) :=
  fun i : Fin n => shorten b (T i.succ)

theorem remove (T : Fin (n+1) → Sq (Fin (n+1))) (d : Fin (n+1) → ℂ)
    (ht : T 0 = diagonal d) : disc T = ∑ b, d b * disc (tail b T) := by
  have hh (f : Perm (Fin (n+1)) → ℂ) :
      ∑ p, f p = ∑ i, ∑ q : Perm (Fin n), f (decomposeFin.symm (i,q)) := by
    rw [← Equiv.sum_comp decomposeFin.symm f, Fintype.sum_prod_type]
  unfold disc
  simp_rw [hh]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro τ _
  rw [sum_eq_single i]
  · apply sum_congr rfl
    intro σ _
    rw [Fin.prod_univ_succ,ht,decomposeFin_symm_apply_zero,decomposeFin_symm_apply_zero,
      diagonal_apply_eq]
    have hh' (p : Perm (Fin n)) (a : Fin n) :
        decomposeFin.symm (i,p) a.succ = cut i (p a) := by
      simp [cut,decomposeFin_symm_apply_succ,swap_apply_def]
    simp only [hh',tail,shorten,submatrix_apply,signR,decomposeFin.symm_sign]
    split <;> simp <;> ring
  · intro j _ hj
    apply sum_eq_zero
    intro σ _
    rw [Fin.prod_univ_succ,ht,decomposeFin_symm_apply_zero,decomposeFin_symm_apply_zero,
      diagonal_apply_ne _ hj]
    ring
  · simp

theorem double (A B : Sq (Fin 2)) :
    disc ![A,B] = A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 1 1 * B 0 0 := by
  have hu : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by
    symm
    apply eq_univ_of_card
    have hne : (1 : Perm (Fin 2)) ≠ swap 0 1 := by
      intro e; have := Equiv.congr_fun e 0; simp at this
    simp [hne,Fintype.card_perm]
  have he : (1 : Perm (Fin 2)) ∉ ({swap 0 1} : Finset (Perm (Fin 2))) := by
    simp only [mem_singleton]; intro e; have := Equiv.congr_fun e 0; simp at this
  simp [disc,hu,sum_insert he,signR,Perm.sign_swap (by decide : (0:Fin 2) ≠ 1),
    Fin.prod_univ_succ]
  ring
end Nakano
