module
public import QP.Tail

@[expose] public section
noncomputable section
namespace QP
open Matrix Equiv Finset
open scoped ComplexOrder
variable {m : ℕ}

theorem pad_zero : pad 0 = witness := by
  apply LinearMap.ext
  intro A
  ext i j
  have h (r : Fin 6) : back 0 r = r := Fin.ext (Nat.zero_add r.val)
  have hc : cut 0 A = A := by
    ext r s
    change A (back 0 r) (back 0 s) = _
    rw [h,h]
  have he := pad_rr (m:=0) A i j
  rw [h,h,hc] at he
  exact he

theorem pad_step (m : ℕ) :
    gamma (coeff (pad (m+1))) = (m+1:ℂ) * gamma (coeff (pad m)) := by
  rw [gamma_step (n:=m+6)]
  let g (b : Fin (m+1+6)) (i j : Fin (m+6+1)) :=
    eps b * eps i * eps j * coeff (pad (m+1)) 0 b i j *
      gamma (fun a u v w : Fin (m+6) =>
        coeff (pad (m+1)) a.succ (jump b u) (jump i v) (jump j w))
  have inner (b : Fin (m+1+6)) :
      ∑ i, ∑ j, g b i j = if b.val < m+1 then gamma (coeff (pad m)) else 0 := by
    by_cases hb : b.val < m+1
    · rw [ite_eq_left hb,sum_eq_single 0]
      · rw [sum_eq_single b]
        · unfold g
          rw [first,ite_eq_left ⟨hb,rfl,rfl⟩]
          simp only [tail_tensor b hb]
          by_cases e : b = 0 <;> simp [eps,e]
        · intro j _ hj; simp [g,first,hj]
        · simp
      · intro i _ hi; simp [g,first,hi]
      · simp
    · simp [g,first,show ¬b.val ≤ m by omega]
  change ∑ b, ∑ i, ∑ j, g b i j = _
  simp_rw [inner]
  rw [Fin.sum_univ_add (a:=m+1) (b:=6)]
  have hl (i : Fin (m+1)) : i.val ≤ m := by omega
  have hr (i : Fin 6) : ¬m+1+i.val ≤ m := by omega
  simp [hl,hr]

theorem pad_gamma (m : ℕ) :
    gamma (coeff (pad m)) = -(m.factorial:ℂ) / 128 := by
  induction m with
  | zero => rw [pad_zero,witness_gamma]; norm_num
  | succ m ih => rw [pad_step,ih,Nat.factorial_succ]; push_cast; ring

theorem all_dimensions (n : ℕ) (hn : 6 ≤ n) :
    ∃ H : Sq n →ₗ[ℂ] Sq n, bistochastic H ∧
      phi H = -((n-6).factorial:ℂ) / (128 * (n.factorial : ℂ)) ∧ phi H < 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨pad m,pad_bistochastic m,?_⟩
  rw [phi_gamma,pad_gamma,Nat.add_sub_cancel_right]
  constructor
  · ring
  · have h1 : (0:ℂ) < (m.factorial:ℂ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (0:ℂ) < ((m+6).factorial:ℂ) := by exact_mod_cast Nat.factorial_pos _
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr h1) (by norm_num)) h2
end QP
