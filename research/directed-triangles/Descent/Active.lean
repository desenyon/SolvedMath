import Descent.Minimal

/-! Construct a core for either order 3d or 3d−1, unless there is a
vertex whose indegree is at most n−2d−2. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T S : Finset V} {d : ℕ}

open scoped Classical in
def boundaryRows (r : V → V → Prop) (d : ℕ) : Finset V := univ.filter fun v =>
  (firstNeighbors r v).card = d ∧ 2*d+(incoming r v).card+1 = Fintype.card V

@[simp] theorem mem_boundaryRows {v : V} :
    v ∈ boundaryRows r d ↔ (firstNeighbors r v).card = d ∧
      2*d+(incoming r v).card+1 = Fintype.card V := by
  classical
  simp [boundaryRows]

theorem Residual.boundary_squares (h : Residual r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hm : ∀ v ∈ T, margin r v = 0) (hs : T ⊆ boundaryRows r d) : Squares r T := by
  intro x hx y hy hxy
  have hn : ¬incoming r x ⊆ incoming r y := by
    intro hsub
    have he := eq_of_subset_of_card_le hsub (by
      have := (mem_boundaryRows.mp (hs hx)).2
      have := (mem_boundaryRows.mp (hs hy)).2
      omega)
    exact hr.loopless x (mem_incoming.mp (he.symm ▸ (mem_incoming.mpr hxy)))
  obtain ⟨p,hpx,hpy⟩ := not_subset.mp hn
  have hpx' := mem_incoming.mp hpx
  have hp := (two_steps hr ht hpx' hxy).resolve_left (mt mem_incoming.mpr hpy)
  have hn' := mem_neutral.mp hp
  obtain ⟨u,hu,hyu,hup⟩ := h.reaches hr ht hm hy
    (mem_neutral.mpr ⟨hn'.1.symm,hn'.2.2,hn'.2.1⟩)
  have hun := (two_steps hr ht hup hpx').resolve_left (fun hux => ht ⟨x,y,u,hxy,hyu,hux⟩)
  obtain ⟨v,hv,huv,hvx⟩ := h.reaches hr ht hm hu hun
  exact ⟨u,hu,v,hv,hyu,huv,hvx⟩

namespace Obstruction
variable [Nonempty V] (k : Obstruction r d)
include k

theorem overlap (hi : ∀ x, Fintype.card V ≤ 2*d + (incoming r x).card + 1)
    (x y z : V) (e : r x z) (f : r y z) : ∃ w, entry r x w = 0 ∧ entry r y w = 0 := by
  by_cases he : x = y
  · subst y
    exact ⟨x,entry_diag k.oriented x,entry_diag k.oriented x⟩
  rcases k.order.eq_or_lt with eq|lt
  · have b (v) : d ≤ (incoming r v).card+1 := by have := hi v;omega
    obtain ⟨u,hu,hu'⟩ := common_closed k.oriented k.free k.order (k.out z) (b x) (b y) e f
    exact ⟨u,(zero_col k.oriented).mpr hu,(zero_col k.oriented).mpr hu'⟩
  obtain ⟨u,ex,ey⟩ := k.predecessor lt he
  exact ⟨u,entry_rev k.oriented ex,entry_rev k.oriented ey⟩

theorem active (hi : ∀ v, Fintype.card V ≤ 2*d+(incoming r v).card+1) :
    ∃ T ⊆ boundaryRows r d, 2 ≤ T.card ∧ Residual r T ∧ ActiveCore r d T := by
  classical
  have hr := k.oriented
  have ht := k.free
  have h2 := d_ge_two hr ht k.order k.out
  have hm (v : V) : 0 ≤ margin r v := by
    have := partition hr v
    have := hi v
    have := k.out v
    unfold margin
    omega
  obtain ⟨T,hT⟩ := residual hr
  have hz := hT.tight hr ht hm
  have sub : T ⊆ boundaryRows r d := by
    intro v hv
    apply mem_boundaryRows.mpr
    have e := hz v hv
    unfold margin at e
    have := k.out v
    have := hi v
    have := partition hr v
    omega
  have hb := hT.balanced hr ht hm
  have cover := hb.cover hr ht k.connected (fun u => by have := k.out u;omega)
  obtain ⟨v,hv⟩ := hb.nonempty
  obtain ⟨u,hu,euv⟩ := cover v
  have hc : 2 ≤ T.card := by
    have l := card_le_card (show ({u,v} : Finset V) ⊆ T from
      insert_subset hu (singleton_subset_iff.mpr hv))
    simpa [different hr euv] using l
  refine ⟨T,sub,hc,hT,hr,ht,k.order,k.out,?_,hT.boundary_squares hr ht hz sub,
    fun _ hx _ hn => hT.reaches hr ht hz hx hn,hb,cover,
    fun x _ y _ z => k.overlap hi x y z⟩
  intro x hx
  have e := hz x hx
  unfold margin at e
  have := (mem_boundaryRows.mp (sub hx)).1
  exact ⟨this,by omega⟩

theorem prime_rows (hi : ∀ v, Fintype.card V ≤ 2*d+(incoming r v).card+1) :
    ∃ T ⊆ boundaryRows r d, Residual r T ∧ ActiveCore r d T ∧
      ∃ S ⊆ T, 8 ≤ S.card ∧ Skeleton r S ∧ ∃ g, Collapse r T S g := by
  obtain ⟨T,hs,ht,hT,c⟩ := k.active hi
  obtain ⟨S,sub,l,g,hg⟩ := c.skeleton ht k.minimal
  exact ⟨T,hs,hT,c,S,sub,l.eight,l,g,hg⟩

end Obstruction
end
end Triangle
