module
public import E.Union

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {F : Type} [CommRing F] [Fintype F]

omit [CommRing F] in
theorem plateau (T : ℕ → Finset F) (h : ∀ i, T i ⊆ T (i+1)) :
    ∃ i ≤ Fintype.card F, T (i+1) ⊆ T i := by
  by_contra! w
  have t (i) (hi : i ≤ Fintype.card F + 1) : i ≤ (T i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have a := card_lt_card (show T i ⊂ T (i+1) from ⟨h i,w i (by omega)⟩)
      exact (ih (by omega)).trans_lt a
  exact (Nat.not_succ_le_self _) ((t _ le_rfl).trans (card_le_univ _))

theorem periods (f : F → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ W : AddSubgroup F, (∀ s, (∀ z, |f (z+s) - f z| ≤ b) → s ∈ W) ∧
      ∀ s ∈ W, ∀ z, |f (z+s) - f z| ≤ 2^Fintype.card F * b := by
  let T (i : ℕ) := univ.filter fun s => ∀ z, |f (z+s) - f z| ≤ 2^i*b
  have mem (i : ℕ) (s : F) : s ∈ T i ↔ ∀ z, |f (z+s) - f z| ≤ 2^i*b := by simp [T]
  have u : Monotone T := by
    intro i j h s hs
    exact (mem _ _).mpr fun z => ((mem _ _).mp hs z).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hb.le)
  obtain ⟨i,hi,h⟩ := plateau T (fun j => u (Nat.le_succ j))
  let W : AddSubgroup F :=
    { carrier := T i
      zero_mem' := (mem _ _).mpr fun z => by simp;positivity
      add_mem' := by
        intro x y hx hy
        apply h
        apply (mem _ _).mpr
        intro z
        have a := (mem i x).mp hx z
        have c := (mem i y).mp hy (z+x)
        rw [← add_assoc,pow_succ]
        exact (abs_sub_le _ (f (z+x)) _).trans (by linarith)
      neg_mem' := by
        intro x hx
        apply (mem _ _).mpr
        intro z
        have a := (mem i x).mp hx (z + -x)
        rwa [add_assoc,neg_add_cancel,_root_.add_zero,abs_sub_comm] at a }
  refine ⟨W,fun s hs => u (Nat.zero_le i) ((mem _ _).mpr (by simpa using hs)),?_⟩
  exact fun s hs => (mem _ _).mp (u hi hs)

theorem close_mass {X : Type} [Fintype X] (p : Dist X) (f : X → F) {b : ℝ}
    (h : ∀ s z, |mass p f (z+s) - mass p f z| ≤ b) (a : F) :
    |mass p f a - 1 / size F| ≤ b := by
  have w (x : F) : |mass p f a - mass p f x| ≤ b := by simpa using h (a-x) x
  have u : |∑ x, (mass p f a - mass p f x)| ≤ size F * b := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => w i)).trans_eq ?_)
    rw [card_univ,nsmul_eq_mul];rfl
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,show ∑ x, mass p f x = 1 from pr_label _ _] at u
  have v := size_pos F
  apply le_of_mul_le_mul_left _ v
  rw [← abs_of_pos v,← abs_mul,abs_of_pos v,mul_sub,mul_div_cancel₀ _ v.ne']
  exact u
