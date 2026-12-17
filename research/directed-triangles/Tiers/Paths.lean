import Adjacent.Setup

/-! On a support with no transitive triangle, a two-step path forces
a comparison between the weights at its ends. In the equality case
every other row must send to one of the first two vertices. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {u v w a : V}
  {S : Finset V} {q : V → ℤ}

def ShortcutFree (r : V → V → Prop) (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i j → r j k → ¬r i k

structure NoShortcuts (r : V → V → Prop) (S : Finset V) (q : V → ℤ) : Prop where
  hr : IsOriented r
  ht : ¬HasTriangle r
  sparse : ShortcutFree r S
  charges : Charges r S q
  cover : ∀ i, ∃ j ∈ S, r j i

namespace NoShortcuts
variable (h : NoShortcuts r S q)
include h

theorem edge (hu : u ∈ S) (hv : v ∈ S) (he : r u v)
    (ha : a ∈ S) (hau : a ≠ u) (hav : a ≠ v) :
    entry r a u + entry r a v ≤ 0 ∧
    (entry r a u + entry r a v = 0 → (r a u ∨ r a v) ∧ ¬r u a ∧ ¬r v a) := by
  have h₁ := h.sparse a ha u hu v hv
  have h₂ := h.sparse u hu a ha v hv
  have h₃ := h.sparse u hu v hv a ha
  have h₄ : ¬r v a ∨ ¬r a u := or_iff_not_imp_left.mpr fun e f =>
    h.ht ⟨u,v,a,he,not_not.mp e,f⟩
  have h₅ := h.hr.asymmetric (u := a) (v := u)
  have h₆ := h.hr.asymmetric (u := a) (v := v)
  have e₁ := entry_limits r a u
  have e₂ := entry_limits r a v
  have z₁ := entry_zero (r := r) hau
  have z₂ := entry_zero (r := r) hav
  rw [← entry_one (r := r) (v := a) (z := u),← entry_one (r := r) (v := a) (z := v)]
  have ha₁ := mt (entry_one (r := r) (v := a) (z := u)).mp
  have ha₂ := mt (entry_one (r := r) (v := a) (z := v)).mp
  by_cases eau : r a u
  · have hne := ha₂ (h₁ eau he)
    have := h₅ eau
    have hnv := h₄.resolve_right (not_not.mpr eau)
    rw [entry_one.mpr eau]
    constructor
    · have := mt z₂ hnv;omega
    exact fun _ => ⟨.inl rfl,by assumption,by assumption⟩
  by_cases eav : r a v
  · have := ha₁ eau
    have hna : ¬r u a := fun f => h₂ f eav he
    rw [entry_one.mpr eav]
    constructor
    · have := mt z₁ hna;omega
    exact fun _ => ⟨.inr rfl,hna,h₆ eav⟩
  have := ha₁ eau
  have := ha₂ eav
  refine ⟨by omega,fun k => ?_⟩
  exact False.elim (h₃ he (z₂ (by omega)) (z₁ (by omega)))

theorem last (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (he : r u v) (hf : r v w) :
    entry r w u + entry r w v = -1 := by
  have hn : u ∈ neutral r w := mem_neutral.mpr ⟨apart h.hr he hf,
    fun e => h.ht ⟨u,v,w,he,hf,e⟩,h.sparse u hu v hv w hw he hf⟩
  rw [entry_minus.mpr hn,entry_rev h.hr hf,add_zero]

theorem path (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (he : r u v) (hf : r v w) (hle : q u ≤ q w) :
    q u = q w ∧ ∀ a ∈ S, a ≠ u → a ≠ v → a ≠ w →
      (r a u ∨ r a v) ∧ ¬r u a ∧ ¬r v a := by
  classical
  let f := fun i => q i * (entry r i u + entry r i v)
  let g := fun i => (if i = u then q i else 0) - (if i = w then q i else 0)
  have hf₀ : ∑ i ∈ S, f i = 0 := by
    simp only [f,mul_add,sum_add_distrib,h.charges.column,zero_add]
  have hg : ∑ i ∈ S, g i = q u - q w := by
    simp [g,sum_sub_distrib,hu,hw]
  have hbound (i : V) (hi : i ∈ S) : f i ≤ g i := by
    by_cases h₁ : i = u
    · subst i
      simp [f,g,entry_diag h.hr,entry_one.mpr he,apart h.hr he hf]
    by_cases h₂ : i = w
    · subst i
      simp [f,g,h₁,h.last hu hv hw he hf]
    simp only [g,ite_eq_right h₁,ite_eq_right h₂,sub_zero]
    by_cases h₃ : i = v
    · subst i
      simp [f,entry_diag h.hr,entry_rev h.hr he]
    exact mul_nonpos_of_nonneg_of_nonpos (h.charges.pos i hi).le (h.edge hu hv he hi h₁ h₃).1
  have hs := sum_le_sum hbound
  refine ⟨by omega,?_⟩
  intro a ha hau hav haw
  have heq : f a = g a := by
    by_contra hn
    have := sum_lt_sum hbound ⟨a,ha,lt_of_le_of_ne (hbound a ha) hn⟩
    omega
  simp only [f,g,ite_eq_right hau,ite_eq_right haw,sub_zero] at heq
  exact (h.edge hu hv he ha hau hav).2
    ((mul_eq_zero.mp heq).resolve_left (h.charges.pos a ha).ne')

end NoShortcuts
end
end Triangle
