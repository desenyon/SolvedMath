import Three

/-! Reuse the finite classification of square paths, dropping its
earlier weight hypothesis. Only the paths and cycles enter here. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {S : Finset V}
  {x y : V}

namespace Shape
variable (k : Shape r S)
include k

theorem link (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    r x y ∨ r y x ∨ ∃ u ∈ S, r x u ∧ r u y := by
  by_cases e : r x y
  · exact .inl e
  by_cases f : r y x
  · exact .inr (.inl f)
  exact .inr (.inr (k.via x hx y hy (mem_neutral.mpr ⟨hne.symm,e,f⟩)))

theorem escape (hx : x ∈ S) (hy : y ∈ S) (e : r x y) :
    ∃ u ∈ S, r y u ∧ ¬r x u := by
  obtain ⟨u,hu,v,_,ey,euv,evx⟩ := k.sq x hx y hy e
  exact ⟨u,hu,ey,fun ex => k.ht ⟨x,u,v,ex,euv,evx⟩⟩

end Shape
variable {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {a b c d e f g : V}

set_option maxHeartbeats 2000000 in
theorem Shape.patterns [DecidableEq V] (k : Shape r T)
    (hs : T = {a,b,c,d,e,f,g})
    (na : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g)
    (_nb : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g)
    (nc : c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g)
    (nd : d ≠ e ∧ d ≠ f ∧ d ≠ g) (ne : e ≠ f ∧ e ≠ g) (_nf : f ≠ g)
    (ab : r a b) (ac : r a c) (bc : r b c) (bd : r b d)
    (de : r d e) (ea : r e a) (fb : r f b)
    (path : (r c e ∧ r e f) ∨ (r c g ∧ r g f)) :
    Patterns r a b c d e f g := by
  have ha : a ∈ T := by simp [hs]
  have hb : b ∈ T := by simp [hs]
  have hc : c ∈ T := by simp [hs]
  have hd : d ∈ T := by simp [hs]
  have he : e ∈ T := by simp [hs]
  have hf : f ∈ T := by simp [hs]
  have hg : g ∈ T := by simp [hs]
  have reach (x y : V) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
      r x y ∨ r y x ∨ (r x a ∧ r a y) ∨ (r x b ∧ r b y) ∨ (r x c ∧ r c y) ∨
      (r x d ∧ r d y) ∨ (r x e ∧ r e y) ∨ (r x f ∧ r f y) ∨ (r x g ∧ r g y) := by
    have all : ∃ u ∈ T, r x u ∧ r u y ∨ r x y ∨ r y x := by
      rcases k.link hx hy hne with h|h|⟨u,hu,h⟩
      · exact ⟨y,hy,.inr (.inl h)⟩
      · exact ⟨y,hy,.inr (.inr h)⟩
      exact ⟨u,hu,.inl h⟩
    rw [hs] at all
    simp only [exists_mem_insert,mem_singleton,exists_eq_left] at all
    grind
  have escape (x y : V) (hx : x ∈ T) (hy : y ∈ T) (ex : r x y) :
      (r y a ∧ ¬r x a) ∨ (r y b ∧ ¬r x b) ∨ (r y c ∧ ¬r x c) ∨
      (r y d ∧ ¬r x d) ∨ (r y e ∧ ¬r x e) ∨ (r y f ∧ ¬r x f) ∨
      (r y g ∧ ¬r x g) := by
    have p := k.escape hx hy ex
    simpa only [hs,exists_mem_insert,mem_singleton,exists_eq_left] using p
  have anti (x y : V) (h : r x y) : ¬r y x := k.hr.asymmetric h
  have loop (x : V) : ¬r x x := k.hr.loopless x
  have tri (x y z : V) (h : r x y) (l : r y z) : ¬r z x :=
    fun m => k.ht ⟨x,y,z,h,l,m⟩
  unfold Patterns
  grind (splits := 100) only

end
end Triangle.Strict
