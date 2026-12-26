module
public import N.Drop
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset Equiv
def two (A C : Form) (i j : I) : ℂ :=
  A i i * C j j - A i j * C j i - A j i * C i j + A j j * C i i

theorem diag_top (x y : I → ℂ) (A C : Form) :
    top (diagonal x) (diagonal y) A C =
      ∑ b : I, x b * ∑ k : Fin 3, y (cut b k) *
        two A C (cut b (cut k 0)) (cut b (cut k 1)) := by
  rw [top,remove _ x (by rfl)]
  apply sum_congr rfl
  intro b _
  have hc : tail b ![diagonal x,diagonal y,A,C] 0 = diagonal (fun j => y (cut b j)) := by
    change shorten b (diagonal y) = _
    have hi : Function.Injective (cut b) := by
      intro i j; exact (show ∀ b : I, ∀ i j : Fin 3, cut b i = cut b j → i = j by decide +kernel) b i j
    ext i j
    simp [shorten,diagonal_apply,hi.eq_iff]
  rw [remove _ _ hc]
  congr 1
  apply sum_congr rfl
  intro k _
  have e : tail k (tail b ![diagonal x,diagonal y,A,C]) =
      ![shorten k (shorten b A),shorten k (shorten b C)] := by
    funext i
    fin_cases i <;> rfl
  rw [e,double]
  rfl
end Nakano
