module
public import K.Stable
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

def send (W : Sq n) : Sq n →ₗ[ℂ] Sq n :=
  ∑ i, ∑ j, W i j • spike (Pi.single i 1) (Pi.single j 1)

theorem add_sum {α : Type*} (s : Finset α) (A : α → Sq n →ₗ[ℂ] Sq n)
    (h : Hered H) (hA : ∀ i, ∀ G, Hered G → Hered (G + A i)) :
    Hered (H + ∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm (A i),←add_assoc]
    exact hA i _ ih

theorem send_good (h : Hered H) {W : Sq n} (hw : ∀ i j, 0 ≤ W i j) :
    Hered (H + send W) := by
  apply add_sum _ _ h
  intro i G hG
  apply add_sum _ _ hG
  intro j A hA
  exact add_spike hA _ _ (hw i j)

theorem send_pos {W : Sq n} (hw : ∀ i j, 0 ≤ W i j) : Positive (send W) := by
  intro X hx
  simp only [send,LinearMap.sum_apply,LinearMap.smul_apply]
  apply posSemidef_sum
  intro i _
  apply posSemidef_sum
  intro j _
  exact (hx.mul_mul_conjTranspose_same _).smul (hw i j)

theorem send_entry (W : Sq n) (a b i j : Fin n) :
    coeff (send W) a b i j = if a = b ∧ i = j then W i a else 0 := by
  have e (u v : Fin n → ℂ) : spike u v (single a b 1) i j =
      u i * star (v a) * star (u j * star (v b)) := spike_entry u v a b i j
  simp only [coeff,send,LinearMap.sum_apply,LinearMap.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,e]
  rw [sum_eq_single i]
  · rw [sum_eq_single a]
    · by_cases hab : a = b <;> by_cases hij : i = j <;>
        simp [hab,hij,eq_comm]
    · intro k _ hk
      simp [Pi.single_apply,Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Pi.single_apply,Ne.symm hk]
  · simp

theorem coeff_ext {G : Sq n →ₗ[ℂ] Sq n} (he : ∀ a b i j, coeff H a b i j = coeff G a b i j) :
    H = G := by
  apply LinearMap.ext
  intro X
  ext i j
  rw [expand,expand G]; simp only [he]

theorem marginal [Nonempty (Fin n)] (hp : Positive H)
    (hr : ∀ i j, (∑ a, coeff H a a i j) = if i = j then 1 else 0)
    (hc : ∀ a b, (∑ i, coeff H a b i i) = if a = b then 1 else 0) :
    bistochastic H := by
  refine ⟨hp,?_,?_⟩
  · ext i j
    rw [expand]
    simp [one_apply,hr]
  intro X
  induction X using Matrix.induction_on with
  | h_add X Y h k => rw [map_add,trace_add,h,k,trace_add]
  | h_std_basis i j x =>
    have e : (H (single i j 1)).trace = (single i j (1:ℂ)).trace := by
      have hh : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
        by_cases he : i = j
        · subst j; simp
        · rw [trace_single_eq_of_ne _ _ _ he,ite_eq_right he]
      rw [hh]
      exact hc _ _
    rw [show single i j x = x • single i j (1:ℂ) by simp,map_smul,trace_smul,e,trace_smul]
end Slice
