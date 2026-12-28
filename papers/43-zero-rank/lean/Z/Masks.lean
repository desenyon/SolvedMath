module
public import Z.Base

@[expose] public section
noncomputable section
namespace Vanish
open Finset

structure Tile (m a b : ℕ) (S T : Finset ℕ) : Prop where
  zeroS : 0 ∈ S
  zeroT : 0 ∈ T
  boundS : ∀ x ∈ S, x ≤ a
  boundT : ∀ y ∈ T, y ≤ b
  cover : ∀ z < m, ∃ x ∈ S, ∃ y ∈ T, x + y = z
  unique : ∀ x ∈ S, ∀ y ∈ T, ∀ u ∈ S, ∀ v ∈ T, x+y=u+v → x=u

variable {m a b : ℕ} {S T : Finset ℕ}

theorem flipTile (h : Tile m a b S T) : Tile m b a T S := by
  refine ⟨h.zeroT,h.zeroS,h.boundT,h.boundS,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,hz'⟩ := h.cover z hz
    exact ⟨y,hy,x,hx,by omega⟩
  · intro x hx y hy u hu v hv he
    have := h.unique y hy x hx v hv u hu (by omega)
    omega

theorem extendTile (h : Tile m a b S T) (he : a+b+1=m) :
    Tile (2*m) (a+m) b (S ∪ S.image (·+m)) T := by
  refine ⟨mem_union_left _ h.zeroS,h.zeroT,?_,h.boundT,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h' | h'
    · have := h.boundS _ h'; omega
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    have := h.boundS _ hu
    omega
  · intro z hz
    by_cases hz' : z<m
    · obtain ⟨x,hx,y,hy,e⟩ := h.cover z hz'
      exact ⟨x,mem_union_left _ hx,y,hy,e⟩
    obtain ⟨x,hx,y,hy,e⟩ := h.cover (z-m) (by omega)
    exact ⟨x+m,mem_union_right _ (mem_image_of_mem _ hx),y,hy,by omega⟩
  · intro x hx y hy u hu v hv e
    have h1 := h.boundT _ hy
    have h2 := h.boundT _ hv
    rcases mem_union.mp hx with h' | h' <;> rcases mem_union.mp hu with g | g
    · exact h.unique _ h' _ hy _ g _ hv e
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      have := h.boundS _ h'; omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      have := h.boundS _ g; omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp g
      have := h.unique _ hi _ hy _ hj _ hv (by omega)
      omega

theorem tiles (k : ℕ) (he : a+b+1 = 2^k) :
    ∃ S T, Tile (2^k) a b S T := by
  induction k generalizing a b with
  | zero =>
    refine ⟨{0},{0},by simp,by simp,by simp,by simp,?_,by simp⟩
    intro z hz
    exact ⟨0,by simp,0,by simp,by rw [pow_zero] at hz; omega⟩
  | succ k ih =>
    rw [pow_succ'] at he ⊢
    by_cases ha : 2^k ≤ a
    · have h : a-2^k+b+1 = 2^k := by omega
      obtain ⟨S,T,t⟩ := ih h
      exact ⟨_,_,by simpa only [Nat.sub_add_cancel ha] using extendTile t h⟩
    have hb : 2^k ≤ b := by omega
    have h : b-2^k+a+1 = 2^k := by omega
    obtain ⟨S,T,t⟩ := ih h
    exact ⟨_,_,by simpa only [Nat.sub_add_cancel hb] using flipTile (extendTile t h)⟩
