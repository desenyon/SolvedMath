import Pruning
import ExcludeTip

/-! A directed four-cycle u → w → v → z → u with v split
into the ordered pair t → v, inheriting the external edges. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y t u v w z : V}
  {p q : V → ℤ} {a : ℤ}

structure SplitCycle (r : V → V → Prop) (y t u v w z : V) : Prop where
  cover : firstNeighbors r y = {t,u,v,w,z}
  uw : r u w
  wv : r w v
  vz : r v z
  zu : r z u
  wt : r w t
  tv : r t v
  tz : r t z

theorem SplitCycle.members (g : SplitCycle r y t u v w z) :
    r y t ∧ r y u ∧ r y v ∧ r y w ∧ r y z := by
  have m (i) (hi : i ∈ ({t,u,v,w,z} : Finset V)) := mem_firstNeighbors.mp (g.cover.symm ▸ hi :
    i ∈ firstNeighbors r y)
  exact ⟨m t (by simp),m u (by simp),m v (by simp),m w (by simp),m z (by simp)⟩

theorem SplitCycle.equations (g : SplitCycle r y t u v w z) (h : Single r x y) (k : Packed r)
    (l : Levels r p q a) :
    weight p (firstNeighbors r y) = p t + (p u + (p v + (p w + p z))) ∧
    3*weight p (absent r x t) = lossU r p a x y - weight p (firstNeighbors r y) +
      p t + 3*(p v + p z) ∧
    3*weight p (absent r x u) = lossU r p a x y - weight p (firstNeighbors r y) +
      p u + 3*p w ∧
    3*weight p (absent r x v) = lossU r p a x y - weight p (firstNeighbors r y) +
      p v + 3*p z ∧
    3*weight p (absent r x w) = lossU r p a x y - weight p (firstNeighbors r y) +
      p w + 3*(p t + p v) ∧
    3*weight p (absent r x z) = lossU r p a x y - weight p (firstNeighbors r y) +
      p z + 3*p u := by
  have hr := k.oriented
  have tu := (apart hr g.uw g.wt).symm
  have tv := different hr g.tv
  have tw := (different hr g.wt).symm
  have tz := different hr g.tz
  have uv := apart hr g.uw g.wv
  have uw := different hr g.uw
  have uz := (different hr g.zu).symm
  have vw := (different hr g.wv).symm
  have vz := different hr g.vz
  have wz := apart hr g.wv g.vz
  have bad {i j k' : V} (ij : r i j) (jk : r j k') : ¬r k' i :=
    fun ki => k.free ⟨i,j,k',ij,jk,ki⟩
  constructor
  · simp [weight,g.cover,tu,tv,tw,tz,uv,uw,uz,vw,vz,wz]
  have out (i) : weight p (localOut r y i) =
      (if r i t then p t else 0) + ((if r i u then p u else 0) +
      ((if r i v then p v else 0) + ((if r i w then p w else 0) +
      (if r i z then p z else 0)))) := by
    have e : localOut r y i = (firstNeighbors r y).filter (r i) := by ext; simp [and_comm]
    rw [e,weight,sum_filter]
    simp [g.cover,tu,tv,tw,tz,uv,uw,uz,vw,vz,wz]
  obtain ⟨yt,yu,yv,yw,yz⟩ := g.members
  have A := h.balance k l yt
  have B := h.balance k l yu
  have C := h.balance k l yv
  have E := h.balance k l yw
  have F := h.balance k l yz
  simp only [out,hr.loopless,g.uw,g.wv,g.vz,g.zu,g.wt,g.tv,g.tz,
    hr.asymmetric g.uw,hr.asymmetric g.wv,hr.asymmetric g.vz,hr.asymmetric g.zu,
    hr.asymmetric g.wt,hr.asymmetric g.tv,hr.asymmetric g.tz,
    bad g.uw g.wt,bad g.tz g.zu,bad g.uw g.wv,bad g.vz g.zu,bad g.wv g.vz,bad g.zu g.uw,
    ite_true,ite_false,add_zero,zero_add] at A B C E F
  exact ⟨A,B,C,E,F⟩

end
end Triangle.Strict
