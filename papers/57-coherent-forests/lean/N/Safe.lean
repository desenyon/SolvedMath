module
public import N.Star

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

def Danger (G : Ends E V) (v : V) (D : Set E) (a b : E) :=
  a ∈ D ∧ b ∈ D ∧ ∃ W, v ∉ W ∧ tip G v a ∈ W ∧ tip G v b ∈ W ∧ Tight G 2 D W

theorem flip (h : Danger G v D a b) : Danger G v D b a := by
  obtain ⟨i,j,W,t,p,q,f⟩ := h
  exact ⟨j,i,W,t,q,p,f⟩

variable [Finite E] [Finite V]

theorem onlyOne (s : Sparse G 2 D) (pa : hit G v a) (pb : hit G v b) (pc : hit G v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬(Danger G v D a b ∧ Danger G v D a c) := by
  rintro ⟨⟨ha,hb,W,w,p,q,f⟩,⟨_,hc,U,u,d,r,g⟩⟩
  let J := W ∪ U
  have t : Tight G 2 D J := (combine s f g ⟨_,p,d⟩).1
  have e : v ∉ J := fun h => h.elim w u
  have z := s (insert v J) (insert_nonempty _ _)
  rw [ncard_insert_of_notMem e] at z
  have l : occ G D J ∪ {a,b,c} ⊆ occ G D (insert v J) := by
    rintro x (h|h)
    · exact ⟨h.1,grow h.2 (subset_insert _ _)⟩
    rcases h with h|h|h
    · subst x; exact ⟨ha,(ends pa _).mpr ⟨Or.inl rfl,Or.inr (Or.inl p)⟩⟩
    · subst x; exact ⟨hb,(ends pb _).mpr ⟨Or.inl rfl,Or.inr (Or.inl q)⟩⟩
    change x = c at h
    subst x; exact ⟨hc,(ends pc _).mpr ⟨Or.inl rfl,Or.inr (Or.inr r)⟩⟩
  have i : Disjoint (occ G D J) {a,b,c} := by
    apply disjoint_left.mpr
    intro x hx h
    have j : hit G v x := by
      simp only [mem_insert_iff,mem_singleton_iff] at h
      grind
    exact e ((ends j _).mp hx.2).1
  have m := ncard_le_ncard l
  rw [join i,ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at m
  unfold Tight at t
  omega

theorem choosePair (l : Sparse G 2 X) (r : Sparse G 2 Y)
    (pa : hit G v a) (pb : hit G v b) (pc : hit G v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (¬Danger G v X a b ∧ ¬Danger G v Y a b) ∨
    (¬Danger G v X a c ∧ ¬Danger G v Y a c) ∨
    (¬Danger G v X b c ∧ ¬Danger G v Y b c) := by
  have p (D : Set E) (s : Sparse G 2 D) :
      ¬(Danger G v D a b ∧ Danger G v D a c) ∧
      ¬(Danger G v D a b ∧ Danger G v D b c) ∧
      ¬(Danger G v D a c ∧ Danger G v D b c) :=
    ⟨onlyOne s pa pb pc ab ac bc,fun h => onlyOne s pb pa pc ab.symm bc ac ⟨flip h.1,h.2⟩,
      fun h => onlyOne s pc pa pb ac.symm bc.symm ab ⟨flip h.1,flip h.2⟩⟩
  have x := p X l
  have y := p Y r
  tauto
