import Ramsey.Base

/-! The 13-vertex cyclic coloring and every larger order. -/
namespace DoubleStar
def band (i : ℕ) : Fin 3 :=
  if i=1 ∨ i=5 ∨ i=8 ∨ i=12 then 0 else if i=2 ∨ i=3 ∨ i=10 ∨ i=11 then 1 else 2

def base13 : Coloring (Fin 13) (Fin 3) where
  col i j := band ((j-i).val)
  symm := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem witness13 : ∀ i j c, i = j ∨ base13.col i j ≠ c →
    ∃ z, Common base13 i j c z := by
  unfold Common; decide +kernel

def repeat13 (n : ℕ) : Coloring (Fin n) (Fin 3) where
  col i j := base13.col (i.val : Fin 13) (j.val : Fin 13)
  symm _ _ := base13.symm _ _

theorem large_cases (a b : ℕ) (h : 11 ≤ a+b) : Bad 3 a b (a+b+2) := by
  refine ⟨_,inferInstance,repeat13 (a+b+2),Fintype.card_fin _,?_⟩
  apply obstruction (W:=Fin 1) _ _ _ (by simp)
  intro i j c _ hc
  obtain ⟨z,p,q,r,s⟩ := witness13 (i.val : Fin 13) (j.val : Fin 13) c (Or.inr hc)
  let w : Fin (a+b+2) := ⟨z.val,by omega⟩
  have e : (w.val : Fin 13) = z := by simp [w]
  refine ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _,fun _ => ?_⟩
  change Common (repeat13 _) i j c w
  refine ⟨?_,?_,?_,?_⟩
  · intro hi; rw [hi] at e; exact p e.symm
  · intro hj; rw [hj] at e; exact q e.symm
  · change base13.col _ (w.val : Fin 13) = c; rwa [e]
  · change base13.col _ (w.val : Fin 13) = c; rwa [e]

theorem balanced_large (a : ℕ) (h : 6 ≤ a) : Bad 3 a a (2*a+2) := by
  rw [two_mul]; exact large_cases _ _ (by omega)
end DoubleStar
