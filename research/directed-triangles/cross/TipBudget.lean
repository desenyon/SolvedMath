import FourTip

/-! Weights and the sink inequality for the two remaining diagrams. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u v w z : V}
  {p q : V → ℤ} {a : ℤ}

theorem Tip.members (t : Tip r y u v w z) : r y u ∧ r y v ∧ r y w ∧ r y z := by
  have m (i) (hi : i ∈ ({u,v,w,z} : Finset V)) := mem_firstNeighbors.mp (t.cover.symm ▸ hi :
    i ∈ firstNeighbors r y)
  exact ⟨m u (by simp),m v (by simp),m w (by simp),m z (by simp)⟩

theorem Tip.only_sink (t : Tip r y u v w z) (k : Packed r) : sinks r y = {z} := by
  obtain ⟨yu,yv,yw,yz⟩ := t.members
  have cases (i) (yi : r y i) : i = u ∨ i = v ∨ i = w ∨ i = z := by
    have := mem_firstNeighbors.mpr yi
    rwa [t.cover,mem_insert,mem_insert,mem_insert,mem_singleton] at this
  ext i
  rw [mem_sinks,mem_singleton]
  constructor
  · rintro ⟨a,b⟩
    rcases cases i a with e|e|e|e
    · exact (b ⟨w,yw,e.symm ▸ t.uw⟩).elim
    · exact (b ⟨w,yw,e.symm ▸ t.vw⟩).elim
    · exact (b ⟨z,yz,e.symm ▸ t.wz⟩).elim
    exact e
  rintro rfl
  refine ⟨yz,?_⟩
  rintro ⟨j,yj,zj⟩
  rcases cases j yj with e|e|e|e
  · exact k.free ⟨_,_,_,t.uw,t.wz,e ▸ zj⟩
  · exact k.free ⟨_,_,_,t.vw,t.wz,e ▸ zj⟩
  · exact k.oriented.asymmetric t.wz (e ▸ zj)
  exact k.oriented.loopless _ (e ▸ zj)

theorem Tip.budget (t : Tip r y u v w z) (h : Single r x y) (k : Packed r)
    (l : Levels r p q a) :
    excessL r p a x + 3*weight p (crossInto r x {z}) ≤
      2*weight p (absent r x z) + 3*(p u+p v) := by
  have mem := t.members.2.2.2
  have sub := singleton_subset_iff.mpr (mem_firstNeighbors.mpr mem)
  have m : uncovered r x {z} = absent r x z := by ext; simp
  have small : uncovered r x {z} ≠ incoming r x := by
    obtain ⟨i,zi,ix⟩ := k.via (neutral_swap ((h.targets k z).mp mem))
    intro eq
    have hz : i ∈ absent r x z := m ▸ (eq.symm ▸ mem_incoming.mpr ix : i ∈ uncovered r x {z})
    exact (mem_absent.mp hz).2 zi
  have g := h.subset_bound k l sub small
  rw [m] at g
  have hp (i) := (l.left i).le
  have up : unguardedU r y {z} ⊆ ({u,v} : Finset V) := by
    intro i hi
    obtain ⟨e,ne,miss⟩ := mem_filter.mp hi
    rw [t.cover,mem_insert,mem_insert,mem_insert,mem_singleton] at e
    rcases e with f|f|f|f
    · exact mem_insert.mpr (.inl f)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr f))
    · exact (miss z (mem_singleton_self _) (f.symm ▸ t.wz)).elim
    exact (ne (mem_singleton.mpr f)).elim
  have le := weight_mono hp up
  have b : weight p {u,v} = p u + p v := by simp [weight,t.uv]
  have pos : 0 ≤ weight p (commonU r y {z}) := sum_nonneg fun i _ => hp i
  omega

theorem Tip.equations (t : Tip r y u v w z) (h : Single r x y) (k : Packed r)
    (l : Levels r p q a) :
    3*weight p (absent r x u) = lossU r p a x y - p v + 2*p w - p z +
        3*(if r u v then p v else 0) ∧
    3*weight p (absent r x v) = lossU r p a x y - p u + 2*p w - p z ∧
    3*weight p (absent r x w) = lossU r p a x y - p u - p v + 2*p z ∧
    3*weight p (absent r x z) = lossU r p a x y - p u - p v - p w := by
  have hr := k.oriented
  have uv := t.uv
  have uw := different hr t.uw
  have vw := different hr t.vw
  have uz := apart hr t.uw t.wz
  have vz := apart hr t.vw t.wz
  have wz := different hr t.wz
  have zu : ¬r z u := fun e => k.free ⟨u,w,z,t.uw,t.wz,e⟩
  have zv : ¬r z v := fun e => k.free ⟨v,w,z,t.vw,t.wz,e⟩
  have mass : weight p (firstNeighbors r y) = p u + (p v + (p w + p z)) := by
    simp [weight,t.cover,uv,uw,vw,uz,vz,wz]
  have out (i) : weight p (localOut r y i) =
      (if r i u then p u else 0) + ((if r i v then p v else 0) +
      ((if r i w then p w else 0) + (if r i z then p z else 0))) := by
    have e : localOut r y i = (firstNeighbors r y).filter (r i) := by ext; simp [and_comm]
    rw [e,weight,sum_filter]
    simp [t.cover,uv,uw,vw,uz,vz,wz]
  obtain ⟨yu,yv,yw,yz⟩ := t.members
  have A := h.balance k l yu
  have B := h.balance k l yv
  have C := h.balance k l yw
  have E := h.balance k l yz
  simp only [out,mass,hr.loopless,t.uw,t.vw,t.wz,t.vu,t.uz,t.vz,hr.asymmetric t.uw,
    hr.asymmetric t.vw,hr.asymmetric t.wz,zu,zv,ite_true,ite_false] at A B C E
  omega

end
end Triangle.Strict
