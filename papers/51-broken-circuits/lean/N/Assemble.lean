module
public import N.Route

@[expose] public section
noncomputable section
namespace Binary
open Set
open scoped Classical

variable {d r n : ℕ} {B : Set (Space d)} (L : Frame B r n)

abbrev Index (n r : ℕ) :=
  (Space r × Space r × Family n r) ⊕
  (Space r × Finset (Fin n) × Space r) ⊕
  (Space r × Finset (Fin n) × Space r) ⊕
  (Space r × Space r × Space r)

def group : Index n r → Set (Space d)
  | .inl (a,b,c) => block L a b c
  | .inr (.inl (b,H,y)) => {x | L.a x = 0 ∧ L.b x = b ∧ mask (L.h x) = H ∧ L.y x = y}
  | .inr (.inr (.inl (a,H,y))) => {x | L.a x = a ∧ L.b x = 0 ∧ mask (L.h x) = H ∧ L.y x = y}
  | .inr (.inr (.inr (a,b,y))) =>
    {x | L.a x = a ∧ L.b x = b ∧ mask (L.h x) = Finset.univ ∧ L.y x = y}

theorem all_groups (x : Space d) : ∃ i, x ∈ group L i := by
  by_cases p : L.a x = 0
  · exact ⟨.inr (.inl (L.b x,mask (L.h x),L.y x)),p,rfl,rfl,rfl⟩
  by_cases q : L.b x = 0
  · exact ⟨.inr (.inr (.inl (L.a x,mask (L.h x),L.y x))),rfl,q,rfl,rfl⟩
  by_cases z : mask (L.h x) = Finset.univ
  · exact ⟨.inr (.inr (.inr (L.a x,L.b x,L.y x))),rfl,rfl,z,rfl⟩
  exact ⟨.inl (L.a x,L.b x,route r _ z (L.y x)),p,q,rfl,rfl,z,rfl⟩

variable {o : Space d → ℕ}

theorem single_group (u : Function.Injective o) (a b : Space r) (H : Finset (Fin n)) (y : Space r) :
    ∃ T, FreeBase (geom (Space d)) o T ∧
      ∀ x ∈ (geom (Space d)).E, (L.a x = a ∧ L.b x = b ∧ mask (L.h x) = H ∧ L.y x = y) → x ∈ T := by
  let S := {x ∈ (geom (Space d)).E | L.a x = a ∧ L.b x = b ∧ mask (L.h x) = H ∧ L.y x = y}
  have e : Avoids (geom (Space d)) o S := by
    intro D hd x hx _ h
    obtain ⟨f,_,i,j,ij,_⟩ := circuit_sum hd hx
    obtain ⟨_,e,g,p,q⟩ := h i.property
    obtain ⟨_,m,l,w,v⟩ := h j.property
    exact ij (Subtype.ext (L.inj (e.trans m.symm) (g.trans l.symm) (p.trans w.symm) (q.trans v.symm)))
  obtain ⟨T,z,j⟩ := enlarge u.injOn (show S ⊆ _ from fun _ v => v.1) e
  exact ⟨T,z,fun _ a t => j ⟨a,t⟩⟩

theorem assembled (L : Frame B r n) :
    RootedCover (geom (Space d)) B (Fintype.card (Index n r)) := by
  obtain ⟨o,u,w⟩ := labels (level L)
  have p (i : Index n r) : ∃ T, FreeBase (geom (Space d)) o T ∧
      ∀ x ∈ (geom (Space d)).E, x ∈ group L i → x ∈ T := by
    rcases i with ⟨a,b,c⟩|⟨b,H,y⟩|⟨a,H,y⟩|⟨a,b,y⟩
    · obtain ⟨T,g,m⟩ := block_base L u w a b c
      exact ⟨T,g,fun _ _ h => m h⟩
    · exact single_group L u 0 b H y
    · exact single_group L u a 0 H y
    exact single_group L u a b Finset.univ y
  choose T g z using p
  let j := Fintype.equivFin (Index n r)
  refine ⟨o,u.injOn,level_start L w,fun i => T (j.symm i),fun i => g _,?_⟩
  intro x hx
  obtain ⟨i,e⟩ := all_groups L x
  exact ⟨j i,by simpa using z i x hx e⟩

theorem index_size (n r : ℕ) :
    (n+1)*Fintype.card (Index n r) ≤
      2*2^(r+r+n+r) + (n+1)*(3*2^(r+r+n)+2^(r+r+r)) := by
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
    word_count,pow_add]
  have z := Nat.mul_le_mul_left (2^r*2^r) (slot_count n r)
  rw [pow_succ] at z
  linarith

theorem construct (p : (geom (Space d)).IsBase B) (q : d = r+r+n+r) :
    ∃ k, RootedCover (geom (Space d)) B k ∧
      (n+1)*k ≤ 2*2^d + (n+1)*(3*2^(r+r+n)+2^(r+r+r)) := by
  obtain ⟨L⟩ := makeFrame p q
  exact ⟨_,assembled L,q.symm ▸ index_size n r⟩
