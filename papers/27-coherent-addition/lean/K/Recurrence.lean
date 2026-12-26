module
public import K.Corner
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {n : ℕ}

theorem along (H : Hom n) (v : Fin n → ℂ) (x : ℂ) :
    gamma (W (pad H) (plus v) x) =
    ∑ b, x * (star (plus v b) * gamma (fun a r i j : Fin n =>
      W (pad H) (plus v) x a.succ (jump b r) (jump 0 i) (jump b j))) := by
  rw [gamma_step]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single 0]
  · rw [sum_eq_single b]
    · have he : W (pad H) (plus v) x 0 b 0 b = x * star (plus v b) := by
        simp [W,curve,op_entry]
      rw [he]
      simp only [eps,ite_true]
      split <;> ring
    · intro j _ hj
      simp [W,curve,op_entry,hj]
    · simp
  · intro i _ hi
    simp [W,curve,op_entry,hi]
  · simp

theorem increase (H : Hom n) (v : Fin n → ℂ) (x d : ℂ)
    (hd : HasDerivAt (fun z => gamma (W H v z)) d x) :
    gamma (W (pad H) (plus v) x) = x * (gamma (W H v x) + x*d) := by
  have de := hd.unique (gamma_diff (coeff H) (coeff (op v)) x)
  have hz : (fun a r i j : Fin n =>
      W (pad H) (plus v) x a.succ (jump 0 r) (jump 0 i) (jump 0 j)) = W H v x := by
    funext a r i j
    simp [W,curve,jump,op_entry]
  rw [along,←mul_sum,Fin.sum_univ_succ,hz,plus0,star_one,one_mul,de,mul_sum]
  simp only [pluss,short]
  rfl
end Shift
