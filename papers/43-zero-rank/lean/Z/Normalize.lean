module
public import Z.Parity

@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset Equiv
variable {n m r : ℕ}

theorem standard (A : Mat (Fin n)) (ha : Sign A) (hp : A.permanent=0)
    (o : Fin n) :
    ∃ B : ZSquare n, (encode (rational B)).permanent = 0 ∧ (rational B).rank < A.rank := by
  let u (i : Fin n) := A i o
  let v (j : Fin n) := A o o * A o j
  let M : Mat (Fin n) := Matrix.of fun i j => u i * v j * A i j
  have hm : Sign M := by
    intro i j
    simp only [M,u,v,of_apply]
    rcases ha i o with e|e <;> rcases ha o o with f|f <;>
      rcases ha o j with g|g <;> rcases ha i j with l|l <;> norm_num [e,f,g,l]
  have ho (j : Fin n) : M o j = 1 := by
    rcases ha o j with e|e <;> rcases ha o o with f|f <;> norm_num [M,u,v,e,f]
  have hq (i : Fin n) : M i o = 1 := by
    rcases ha i o with e|e <;> rcases ha o o with f|f <;> norm_num [M,u,v,e,f]
  have h1 : M.permanent = 0 := by
    have he : M.permanent = (∏ i,u i) * (∏ i,v i) * A.permanent := by
      simp only [permanent,M,of_apply,prod_mul_distrib,Equiv.prod_comp,mul_sum]
    rw [he,hp,mul_zero]
  have h2 : M.rank ≤ A.rank := by
    have he : M=diagonal u * A * diagonal v := by
      ext i j
      simp [M,mul_diagonal,diagonal_mul]
      ring
    rw [he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let B : ZSquare n := Matrix.of fun i j => if M i j = 1 then 0 else 1
  have he : encode (rational B) = M := by
    ext i j
    rcases hm i j with e|e <;> norm_num [encode,rational,RingHom.mapMatrix_apply,B,e]
  refine ⟨B,he.symm ▸ h1,?_⟩
  have hr : (encode (rational B)).rank = (rational B).rank+1 := by
    apply rank_blank _ o
    · intro i
      simp [rational,RingHom.mapMatrix_apply,B,hq]
    · intro j
      simp [rational,RingHom.mapMatrix_apply,B,ho]
  rw [he] at hr
  omega

theorem necessary (hn : 0<n) (ha : admissible n m) (h : Possible n r) :
    m≠0 ∧ m<r ∧ r≤n := by
  obtain ⟨A,hs,hp,rfl⟩ := h
  obtain ⟨B,hb,hc⟩ := standard A hs hp ⟨0,hn⟩
  have he : ¬(m=0 ∨ (rational B).rank<m) := fun e => obstruction ha B e hb
  have := rank_le_width A
  omega
