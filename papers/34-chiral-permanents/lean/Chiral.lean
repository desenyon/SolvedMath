module
public import K.Magic
@[expose] public section
noncomputable section
namespace Orbit
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

theorem dominance_failure (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (M : Sq d) (s t : ℝ), 0 < d ∧ M.PosDef ∧
      (M ⊗ₖ M).permanent = ↑s ∧ (M.map conj ⊗ₖ M).permanent = ↑t ∧
      0 < s ∧ 0 < t ∧ s < ε * t := by
  obtain ⟨d,M,s,t,hd,hM,a,b,c⟩ := chiral_failure ε he
  have e : M.map conj = Mᵀ := by
    ext i j
    exact hM.1.apply j i
  exact ⟨d,M,s,t,hd,hM,a,by rw [e,b],c⟩

theorem coefficient_failure :
    ∃ (m : ℕ) (Q : Sq m) (p : ℝ) (N : Counts), 0 < m ∧ Q.PosSemidef ∧
      0 < p ∧ Q.permanent = ↑p ∧ magic m N ∧ (gamma Q N).re < 0 ∧
      (gamma Q N).re < beta m N * p^3 := by
  obtain ⟨m,Q,p,N,hm,hQ,hp,e,h,g⟩ := magic_failure 1 one_pos
  have a : 0 ≤ (beta m N : ℝ) * p^3 := by positivity
  have b : (gamma Q N).re < 0 := by linarith
  exact ⟨m,Q,p,N,hm,hQ,hp,e,h,b,b.trans_le a⟩
end Orbit
