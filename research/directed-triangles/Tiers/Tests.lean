import Tiers.Arcs

/-! Scores attainable from nonnegative integer arc weights are
closed under addition. This lets different targets and the ordinary
vertex weights be checked separately. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {f g : V → ℤ}

def Attains (r : V → V → Prop) (f : V → ℤ) : Prop :=
  ∃ b H : V → V → ℕ, (∀ v t, 0 < b v t → r v t) ∧
    (∀ v t, b v t ≤ H v t) ∧ (∀ v u, r v u → ∀ t, b u t ≤ H v t) ∧
    ∀ v, f v = 2 * ((∑ t, b v t : ℕ) : ℤ) - ((∑ t, H v t : ℕ) : ℤ)

theorem Attains.add (hf : Attains r f) (hg : Attains r g) :
    Attains r (fun v => f v + g v) := by
  obtain ⟨a,A,ha,hA,h₁,hf⟩ := hf
  obtain ⟨b,B,hb,hB,h₂,hg⟩ := hg
  refine ⟨fun v t => a v t + b v t,fun v t => A v t + B v t,?_,
    fun v t => Nat.add_le_add (hA v t) (hB v t),
    fun v u e t => Nat.add_le_add (h₁ v u e t) (h₂ v u e t),?_⟩
  · intro v t h
    dsimp only at h
    by_cases k : 0 < a v t
    · exact ha v t k
    exact hb v t (by omega)
  intro v
  dsimp only
  rw [hf,hg,sum_add_distrib,sum_add_distrib]
  omega

theorem Attains.scale (hf : Attains r f) (n : ℕ) :
    Attains r (fun v => n * f v) := by
  obtain ⟨b,H,hb,hH,hn,he⟩ := hf
  refine ⟨fun v t => n * b v t,fun v t => n * H v t,?_,
    fun v t => Nat.mul_le_mul_left _ (hH v t),
    fun v u e t => Nat.mul_le_mul_left _ (hn v u e t),?_⟩
  · intro v t h
    exact hb v t (Nat.pos_of_mul_pos_left h)
  intro v
  dsimp only
  rw [he,← mul_sum,← mul_sum,Nat.cast_mul,Nat.cast_mul,mul_sub,mul_left_comm]

theorem Attains.witness [Nonempty V] (hf : Attains r f) (hr : IsOriented r) :
    ∃ v, f v ≤ 0 := by
  obtain ⟨b,H,hb,hH,hn,he⟩ := hf
  obtain ⟨v,hv⟩ := arc_bound hr b H hb hH hn
  exact ⟨v,by rw [he];omega⟩

theorem ordinary (hr : IsOriented r) (ht : ¬HasTriangle r)
    (w : V → ℤ) (hw : ∀ v, 0 ≤ w v) : Attains r (fun v => score r v w) := by
  classical
  let b : V → V → ℕ := fun v t => if t ∈ firstNeighbors r v then (w t).toNat else 0
  let c : V → V → ℕ := fun v t => if t ∈ neutral r v then (w t).toNat else 0
  refine ⟨b,fun v t => b v t + c v t,?_,fun v t => Nat.le_add_right _ _,?_,?_⟩
  · intro v t h
    by_contra hn
    simp [b,hn] at h
  · intro v u e t
    by_cases h : r u t
    · rcases two_steps hr ht e h with k|k
      · simp [b,h,k]
      simp only [b,c,ite_eq_left k,ite_eq_left (mem_firstNeighbors.mpr h)]
      exact Nat.le_add_left _ _
    simp [b,h]
  intro v
  have hs (U : Finset V) :
      ((∑ t, if t ∈ U then (w t).toNat else 0 : ℕ) : ℤ) = ∑ t ∈ U, w t := by
    rw [← sum_filter]
    simp [Nat.cast_sum,hw]
  dsimp only
  rw [sum_add_distrib,Nat.cast_add]
  unfold b c score
  rw [hs,hs]
  omega

theorem target (r : V → V → Prop) (z : V) (b H : V → ℕ)
    (hp : ∀ v, 0 < b v → r v z)
    (hs : ∀ v, b v ≤ H v)
    (hn : ∀ v u, r v u → b u ≤ H v) :
    Attains r (fun v => 2 * (b v : ℤ) - H v) := by
  classical
  refine ⟨fun v t => if z = t then b v else 0, fun v t => if z = t then H v else 0,?_,?_,?_,?_⟩
  · intro v t h
    dsimp only at h
    split at h
    · subst t;exact hp v h
    omega
  · intro v t
    dsimp only
    split
    · exact hs v
    exact le_rfl
  · intro v u e t
    dsimp only
    split
    · exact hn v u e
    exact le_rfl
  intro v
  simp

end
end Triangle
