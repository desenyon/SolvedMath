import Seven.Uniform

/-! In the seven-cycle, a pair three steps apart cannot share a
successor. A three-vertex interval of senders would make the column
sum positive. Thus every column has at most two senders. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}
  {n : ℕ} {a b c d e f g : V}

theorem zero_prevents (hr : IsOriented r) (ht : ¬HasTriangle r) {x : V}
    (ab : r a b) (hz : entry r a x = 0) : ¬ r b x := by
  intro h
  exact disjoint_left.mp (avoid hr ht ab) (mem_firstNeighbors.mpr h) ((zero_col hr).mp hz)

namespace Circulant
variable (w : Circulant r T a b c d e f g) (k : SquareCore r n T)
include w k

theorem separated (x : V) : r a x → ¬r d x := by
  intro ha hd
  obtain ⟨y,h₀,h₃⟩ := k.shared ha hd
  have hz := w.equal k y
  have hb := entry_le_zero (zero_prevents k.hr k.ht w.ab h₀)
  have hc := entry_le_zero (zero_prevents k.hr k.ht w.ac h₀)
  have he := entry_le_zero (zero_prevents k.hr k.ht w.de h₃)
  have hf := entry_le_zero (zero_prevents k.hr k.ht w.df h₃)
  have hg : r g y := by
    obtain ⟨v,hv,hy⟩ := k.cover y
    have := entry_one.mpr hy
    rcases (w.names v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      <;> first | assumption | omega
  have he' : entry r e y ≠ 0 := fun h => zero_prevents k.hr k.ht w.eg h hg
  have hf' : entry r f y ≠ 0 := fun h => zero_prevents k.hr k.ht w.fg h hg
  rw [entry_one.mpr hg] at hz
  omega

theorem vanishes (x : V) (ha : ¬r a x) (hb : ¬r b x) (hc : ¬r c x) :
    entry r a x = 0 := by
  have hn : x ∉ neutral r a := by
    intro hn
    obtain ⟨u,hu,hau,hux⟩ := k.reach a w.names.all.1 x hn
    rcases (w.names u).mp hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact k.hr.loopless _ hau
    · exact hb hux
    · exact hc hux
    · exact k.ht ⟨_,_,_,hau,w.df,w.fa⟩
    · exact k.ht ⟨_,_,_,hau,w.ef,w.fa⟩
    · exact k.hr.asymmetric w.fa hau
    · exact k.hr.asymmetric w.ga hau
  simp [entry,mark,blank,ha,hn]

theorem interval (x : V) : ¬(r a x ∧ r b x ∧ r c x) := by
  rintro ⟨ha,hb,hc⟩
  have hd := w.separated k x ha
  have he := w.rotate.separated k x hb
  have hf := w.rotate.rotate.separated k x hc
  have hg : ¬r g x := fun h => w.rotate.rotate.rotate.rotate.rotate.rotate.separated k x h hc
  have hz := w.equal k x
  rw [entry_one.mpr ha,entry_one.mpr hb,entry_one.mpr hc,
    w.rotate.rotate.rotate.vanishes k x hd he hf,
    w.rotate.rotate.rotate.rotate.vanishes k x he hf hg] at hz
  have := entry_limits r f x
  have := entry_limits r g x
  omega

theorem sum_bound (x : V) :
    mark r a x + mark r b x + mark r c x + mark r d x +
    mark r e x + mark r f x + mark r g x ≤ 2 := by
  have pair (i j l m p s t : V) (u : Circulant r T i j l m p s t) :
      mark r i x + mark r m x ≤ 1 ∧ mark r i x + mark r j x + mark r l x ≤ 2 := by
    have := bounds r i x
    have := bounds r j x
    have := bounds r l x
    have := bounds r m x
    constructor
    · by_contra h
      exact u.separated k x (marked.mp (by omega)) (marked.mp (by omega))
    by_contra h
    exact u.interval k x ⟨marked.mp (by omega),marked.mp (by omega),marked.mp (by omega)⟩
  have := pair _ _ _ _ _ _ _ w
  have := pair _ _ _ _ _ _ _ w.rotate
  have := pair _ _ _ _ _ _ _ w.rotate.rotate
  have := pair _ _ _ _ _ _ _ w.rotate.rotate.rotate
  have := pair _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate
  have := pair _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate.rotate
  have := pair _ _ _ _ _ _ _ w.rotate.rotate.rotate.rotate.rotate.rotate
  have := bounds r a x
  have := bounds r b x
  have := bounds r c x
  have := bounds r d x
  have := bounds r e x
  have := bounds r f x
  have := bounds r g x
  omega

theorem impossible : False := by
  have h := sum_le_sum (s := univ) (fun x _ => w.sum_bound k x)
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := w.names.all
  simp only [sum_add_distrib,total_mark,sum_const,card_univ,nsmul_eq_mul,k.size,
    (k.rows a ha).1,(k.rows b hb).1,(k.rows c hc).1,(k.rows d hd).1,
    (k.rows e he).1,(k.rows f hf).1,(k.rows g hg).1] at h
  let : Nonempty V := ⟨a⟩
  have := Fintype.card_pos (α := V)
  have := k.size
  omega

end Circulant
end
end Triangle
