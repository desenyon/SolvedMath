module
public import M.Formula
public import M.LayerCake

@[expose] public section
noncomputable section
namespace Remainder
open Finset Matrix Modulus Sum
open scoped Matrix
variable {n : ℕ}

def Correlation (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.PosSemidef ∧ ∀ i, A i i = 1

def relative {A : Matrix (Fin n) (Fin n) ℝ} (h : Correlation A) : ℝ :=
  top (cofactor_hermitian h.1.1) / A.permanent

def scores (n : ℕ) : Set ℝ :=
  {r | ∃ A : Matrix (Fin n) (Fin n) ℝ, ∃ h : Correlation A, r = relative h}

def bReal (n : ℕ) : ℝ := sSup (scores n)

theorem lieb_floor {B : Type} [Fintype B] [Nonempty B] (V : Fin n → B → ℂ)
    (hv : ∀ i, gram V i i = 1) : 1 ≤ (gram V).permanent.re := by
  induction n with
  | zero => rw [permanent_isEmpty,Complex.one_re]
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    have a := lieb V e
    have u : (gram (V ∘ e ∘ inr)).permanent = 1 := by
      rw [permanent_unique]
      exact hv _
    rw [u,Complex.one_re,mul_one] at a
    exact (ih _ (fun i => hv _)).trans a

theorem per_positive {A : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (h : Correlation A) :
    0 < A.permanent := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨V,e⟩ := lift_gram h.1
  have a : ∀ i, gram V i i = 1 := by intro i; rw [←e]; simp [liftA,h.2]
  have g := lieb_floor V a
  rw [←e,per_lift,Complex.ofReal_re] at g
  exact lt_of_lt_of_le zero_lt_one g

theorem relative_upper {A : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (h : Correlation A) :
    relative h ≤ Real.log n / 2 + 5/2 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨V,e⟩ := lift_gram h.1
  apply (div_le_iff₀ (per_positive hn h)).mpr
  apply top_bound
  intro f
  have b := real_quad hn V f
  rw [←e,form_real,per_lift,Complex.ofReal_re] at b
  exact b

theorem scores_upper (hn : 1 ≤ n) :
    ∀ x ∈ scores n, x ≤ Real.log n / 2 + 5/2 := by
  rintro x ⟨A,h,rfl⟩
  exact relative_upper hn h

theorem bReal_upper (hn : 1 ≤ n) : bReal n ≤ Real.log n / 2 + 5/2 := by
  have h : Correlation (1 : Matrix (Fin n) (Fin n) ℝ) := ⟨PosSemidef.one, by simp⟩
  exact csSup_le ⟨relative h,1,h,rfl⟩ (scores_upper hn)

end Remainder
