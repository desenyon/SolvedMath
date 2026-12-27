module
public import M.Reflect

@[expose] public section
noncomputable section
namespace Modulus
variable {𝕜 : Type} [RCLike 𝕜]
open Equiv Finset RCLike Sum
open scoped ComplexConjugate

variable {I J D : Type}

structure Cross (τ : Perm (I ⊕ J)) : Prop where
  twice : ∀ i, τ (τ i) = i
  fixed : ∀ i, (τ i).isLeft = i.isLeft → τ i = i

def separate (f : (I → D) → 𝕜) (g : (J → D) → 𝕜) (x : I ⊕ J → D) :=
  f (x ∘ inl) * g (x ∘ inr)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D] [Nonempty D]

theorem cross_pos (f : (I → D) → 𝕜) (g : (J → D) → 𝕜)
    {τ : Perm (I ⊕ J)} (h : Cross τ) :
    0 ≤ re (∑ x, conj (separate f g x) * separate f g (x ∘ τ)) := by
  let p := fun i : I ⊕ J => !i.isLeft && (τ i).isLeft
  let q := fun i : I ⊕ J => i.isLeft != (τ i).isLeft
  let H := fun x : I ⊕ J → D => conj (f (x ∘ inl)) * g (x ∘ τ ∘ inr)
  have id (x : I ⊕ J → D) : conj (separate f g x) * separate f g (x ∘ τ) =
      H x * conj (H (x ∘ τ)) := by
    have e : (x ∘ τ) ∘ τ ∘ inr = x ∘ inr := by
      funext i; simp [h.twice]
    unfold H separate
    rw [e,map_mul,map_mul,starRingEnd_self_apply]
    change conj (f (x ∘ inl))*conj (g (x ∘ inr))*
      (f ((x ∘ τ) ∘ inl)*g ((x ∘ τ) ∘ inr)) =
      conj (f (x ∘ inl))*g ((x ∘ τ) ∘ inr)*(f ((x ∘ τ) ∘ inl)*conj (g (x ∘ inr)))
    ring
  simp only [id]
  apply reflect_sum p q
  · intro x y
    have e : splice p x y ∘ inl = x ∘ inl := by
      funext i; simp [splice,p]
    have e' : splice p x y ∘ τ ∘ inr = x ∘ τ ∘ inr := by
      funext i; simp [splice,p,h.twice]
    unfold H; rw [e,e']
  · intro x y
    have e : (splice p x y ∘ τ) ∘ inl = splice q x (y ∘ τ) ∘ inl := by
      funext i
      by_cases w : (τ (inl i)).isLeft = true
      · have ht := h.fixed (inl i) w
        simp [splice,p,q,ht]
      · simp [splice,p,q,h.twice,w]
    have e' : (splice p x y ∘ τ) ∘ τ ∘ inr = splice q x (y ∘ τ) ∘ τ ∘ inr := by
      funext i
      by_cases w : (τ (inr i)).isLeft = false
      · have ht := h.fixed (inr i) w
        simp [splice,p,q,ht]
      · simp [splice,p,q,h.twice,w]
    unfold H; rw [e,e']

end Modulus
