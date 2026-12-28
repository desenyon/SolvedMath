module
public import Z.Masks
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset
variable {m a b : ℕ} [NeZero m] {S T : Finset ℕ}

def circ (m : ℕ) [NeZero m] (S : Finset ℕ) : Mat (Fin m) :=
  Matrix.of fun i j => if (i-j).val ∈ S then 1 else 0

omit [NeZero m] in
theorem wrap {i j : Fin m} (h : i.val < j.val) :
    (i-j).val = m-j.val+i.val := by
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]

theorem lowerCirc (h0 : 0 ∈ S) (h : ∀ x ∈ S, x ≤ a) (he : a+b=m) :
    b ≤ (circ m S).rank := by
  let f : Fin b → Fin m := fun i => ⟨i.val,by omega⟩
  let A := (circ m S).submatrix f f
  have tri : A.IsLowerTriangular := by
    intro i j hij
    have lt : (f i).val < (f j).val := hij
    have hn : (f i - f j).val ∉ S := by
      intro hx
      have := h _ hx
      rw [wrap lt] at this
      dsimp [f] at this
      omega
    exact ite_eq_right hn
  have d : A.det = 1 := by
    rw [det_of_isLowerTriangular _ tri]
    apply prod_eq_one
    intro i _
    simp [A, circ, h0]
  have u : IsUnit A := by rw [isUnit_iff_isUnit_det, d]; exact isUnit_one
  have e := rank_of_isUnit _ u
  rw [Fintype.card_fin] at e
  exact e ▸ (show A.rank ≤ _ from rank_submatrix_le _ _ _)

theorem productCirc (h : Tile m a b S T) (he : a+b+1=m) :
    circ m S * circ m T = vecMulVec (fun _ => 1) (fun _ => 1) := by
  ext i j
  obtain ⟨x,hx,y,hy,e⟩ := h.cover _ (i-j).isLt
  have ex : x < m := by have := h.boundS _ hx; omega
  have ey : y < m := by have := h.boundT _ hy; omega
  let X : Fin m := ⟨x,ex⟩
  let Y : Fin m := ⟨y,ey⟩
  have hxy : X+Y=i-j := by
    apply Fin.ext
    rw [Fin.val_add, Nat.mod_eq_of_lt (show x+y<m by omega)]
    exact e
  rw [Matrix.mul_apply, sum_eq_single_of_mem (i-X) (mem_univ _)]
  · have hg : i-X-j=Y := by rw [show i-X-j=i-j-X by abel, ← hxy]; abel
    simp [vecMulVec_apply,circ, sub_sub_cancel,hg, show X.val ∈ S from hx, show Y.val ∈ T from hy]
  · intro k _ hk
    simp only [circ, of_apply]
    by_cases hu : (i-k).val ∈ S
    · by_cases hv : (k-j).val ∈ T
      · have hs : (i-k).val + (k-j).val = (i-j).val := by
          have ef : i-k+(k-j) = i-j := by abel
          have ev := congrArg Fin.val ef
          rw [Fin.val_add, Nat.mod_eq_of_lt (by have := h.boundS _ hu; have := h.boundT _ hv; omega)] at ev
          exact ev
        have eq : i-k=X := Fin.ext (h.unique _ hu _ hv _ hx _ hy (hs.trans e.symm))
        exact (hk (by rw [← eq]; abel)).elim
      · rw [ite_eq_right hv,mul_zero]
    · rw [ite_eq_right hu,zero_mul]

theorem rankCirc (h : Tile m a b S T) (he : a+b+1=m) :
    (circ m S).rank = b+1 := by
  have l := lowerCirc (b := b+1) h.zeroS h.boundS (by omega : a+(b+1)=m)
  have r := lowerCirc (b := a+1) h.zeroT h.boundT (by omega : b+(a+1)=m)
  have t := rank_mul_ge (circ m S) (circ m T)
  rw [productCirc h he,Fintype.card_fin] at t
  have u := rank_vecMulVec_le (fun _ : Fin m => (1:ℚ)) (fun _ : Fin m => (1:ℚ))
  omega
