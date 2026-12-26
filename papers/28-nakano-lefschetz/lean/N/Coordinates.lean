module
public import N.Answer
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
variable {A B C : Form}

/-- The output coordinates pair a (3,3)-form with each elementary (1,1)-form. -/
def operator (A B C : Form) : Form →ₗ[ℂ] Form where
  toFun X := of fun i j => lef A B C X (single i j 1)
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

theorem coordinate (A B C X : Form) (i j : I) :
    operator A B C X i j =
      disc ![X,single i j 1,A,C] - disc ![X,single i j 1,B,Bᴴ] := rfl

theorem reconstruct (A B C X Y : Form) :
    lef A B C X Y = ∑ i, ∑ j, Y i j * operator A B C X i j := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e : single i j (Y i j) = Y i j • (single i j (1:ℂ) : Form) := by simp
  rw [e,map_smul]
  rfl

theorem nonsingular (h : Positive A B C) (g : Positive A Bᴴ C) :
    Function.Bijective (operator A B C) := by
  have hi : Function.Injective (operator A B C) := by
    intro X Y he
    apply (answer h g).1
    apply LinearMap.ext
    intro Z
    rw [reconstruct,reconstruct A B C Y,he]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl :
    Function.Injective (operator A B C) ↔ _).mp hi⟩
end Nakano
