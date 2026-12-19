import TightSlice
import Mathlib.Combinatorics.Hall.Finite

/-! Match full-load traces to distinct light predecessors without
changing the weight level. Apply this to the upper slice, where all
upper-only traces and the full trace have load one. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V} {q : V → ℝ}

/-- A tight test gives a nonpositive sum on any family closed downwards
within the positive levels it meets. -/
theorem Common.lower_levels (c : Common r q) (m : Mass r w)
    (e : mean (ground r) q (score r w) = 0) (s : Finset X)
    (p : ∀ i ∈ s, 0 < w i)
    (l : ∀ i j, r i ⊆ r j → w i = w j → j ∈ s → i ∈ s) :
    ∑ i ∈ s, value r q i ≤ 0 := by
  have t (i) (hi : i ∈ s) : w i ∈ s.image w := mem_image_of_mem w hi
  rw [← sum_fiberwise_of_maps_to t]
  apply sum_nonpos
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  let u := univ.filter fun i => ∃ j ∈ s, w j = w a ∧ r i ⊆ r j
  have h (i j) (ij : r i ⊆ r j) (hj : j ∈ u) : i ∈ u := by
    obtain ⟨k,hk,g,kj⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,k,hk,g,ij.trans kj⟩
  have eq : s.filter (fun i => w i = w a) = u.filter (fun i => w i = w a) := by
    ext i
    constructor
    · intro hi
      obtain ⟨g,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,g,b,Subset.refl _⟩,b⟩
    intro hi
    obtain ⟨g,b⟩ := mem_filter.mp hi
    obtain ⟨k,hk,gk,ik⟩ := (mem_filter.mp g).2
    exact mem_filter.mpr ⟨l i k ik (b.trans gk.symm) hk,b⟩
  rw [eq]
  exact c.level_lower m e (p a ha) u h

theorem Twins.load_count (c : Common (P r x) q)
    {s t : Finset (Views r x)} (a : s ⊆ t) (p : ∀ i ∈ s, load q i = 1)
    (l : ∑ i ∈ t, value (P r x) q i ≤ 0) :
    s.card ≤ (t.filter fun i => 2 * load q i < 1).card := by
  have e : (∑ i ∈ t, if i ∈ s then (1:ℝ) else 0) = s.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr a]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← e,← sum_boole]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) l
  intro i _
  rw [load_value c]
  by_cases h : i ∈ s
  · rw [p i h,ite_eq_left h]
    norm_num
  rw [ite_eq_right h]
  split
  · linarith only [load_nonneg c i]
  · rename_i n
    linarith only [not_lt.mp n]

theorem Twins.match_load (c : Common (P r x) q) {u : Views r x → ℝ} (m : Mass (P r x) u)
    (e : mean (ground (P r x)) q (score (P r x) u) = 0)
    (s : Finset (Views r x)) (p : ∀ i ∈ s, 0 < u i) (a : ∀ i ∈ s, load q i = 1) :
    ∃ f : ↥s → Views r x, Function.Injective f ∧
      ∀ i, (f i).val ⊂ i.val.val ∧ u (f i) = u i.val ∧ 2 * load q (f i) < 1 := by
  let t (i : ↥s) := univ.filter fun j : Views r x =>
    j.val ⊂ i.val.val ∧ u j = u i.val ∧ 2 * load q j < 1
  have hall (v : Finset ↥s) : v.card ≤ (v.biUnion t).card := by
    let g := v.image (fun i => i.val)
    let d := univ.filter fun j : Views r x => ∃ i ∈ g, j.val ⊆ i.val ∧ u j = u i
    have gs : g ⊆ s := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact k.property
    have gd : g ⊆ d := fun i hi => mem_filter.mpr ⟨mem_univ _,i,hi,Subset.refl _,rfl⟩
    have l : ∑ i ∈ d, value (P r x) q i ≤ 0 := by
      apply c.lower_levels m e
      · intro i hi
        obtain ⟨j,hj,_,b⟩ := (mem_filter.mp hi).2
        rw [b]
        exact p _ (gs hj)
      intro i j ij b hj
      obtain ⟨k,hk,jk,z⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,k,hk,Subset.trans ij jk,b.trans z⟩
    have h := load_count c gd (fun i hi => a i (gs hi)) l
    have card : g.card = v.card := card_image_of_injective _ Subtype.val_injective
    rw [← card]
    refine h.trans (card_le_card ?_)
    intro j hj
    obtain ⟨dj,lj⟩ := mem_filter.mp hj
    obtain ⟨k,hk,jk,z⟩ := (mem_filter.mp dj).2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,⟨jk,?_⟩,z,lj⟩⟩
    intro ij
    have eq : j = i.val := Subtype.ext (Subset.antisymm jk ij)
    rw [eq,a i.val i.property] at lj
    norm_num at lj
  obtain ⟨f,hf,g⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun i => (mem_filter.mp (g i)).2⟩

/-- All traces of weight-positive upper copies containing y and having
load one can be matched simultaneously to distinct repeated traces.
Each match preserves the upper weight and y, and strictly reduces both
inclusion and load. -/
theorem Boundary.slice_matching (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) (s : Finset (Views r x))
    (p : ∀ i ∈ s, 0 < upperSlice r w x y i) (a : ∀ i ∈ s, load q i = 1) :
    ∃ f : ↥s → Views r x, Function.Injective f ∧
      ∀ i, (f i).val ⊂ i.val.val ∧ y ∈ (f i).val ∧
        upperAt r w x (f i) = upperAt r w x i.val ∧ Light r w x q (f i) := by
  obtain ⟨f,hf,k⟩ := match_load c (b.rows.slice_mass x y) (b.tight_slice h c).2 s p a
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨e,g,d⟩ := k i
  have pi := p i i.property
  have pf : 0 < upperSlice r w x y (f i) := g.symm ▸ pi
  have o : Original r x (f i) := by
    by_contra bad
    rw [b.slice_full_load h c bad pf] at d
    norm_num at d
  have yi : y ∈ i.val.val := by
    by_contra n
    simp [upperSlice,n] at pi
  have yj : y ∈ (f i).val := by
    by_contra n
    simp [upperSlice,n] at pf
  rw [upperSlice,ite_eq_left yj] at pf
  rw [upperSlice,ite_eq_left yj,upperSlice,ite_eq_left yi] at g
  have u := present pf
  have j : 0 < cheap r w x (f i) := by
    rw [b.rows.cheap_of_upper (f i) u]
    obtain ⟨m,hm⟩ := o
    rw [lowerAt,← hm,b.table.at_present]
    exact b.all_pos m
  exact ⟨e,yj,g,⟨⟨o,u⟩,j,d⟩⟩

def sliceSources (r : X → Finset V) (w : X → ℝ) (x y : V) :=
  univ.filter fun i : Views r x =>
    0 < upperSlice r w x y i ∧ (¬Original r x i ∨ i.val = kept r x)

/-- Match every upper-only trace containing y, together with the full
trace. This domain is independent of the projected common law. -/
theorem Boundary.match_sources (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) :
    ∃ f : ↥(sliceSources r w x y) → Views r x, Function.Injective f ∧
      ∀ i, (f i).val ⊂ i.val.val ∧ y ∈ (f i).val ∧
        upperAt r w x (f i) = upperAt r w x i.val ∧ Light r w x q (f i) := by
  apply b.slice_matching h c _ (fun i hi => (mem_filter.mp hi).2.1)
  intro i hi
  obtain ⟨p,o|g⟩ := (mem_filter.mp hi).2
  · exact b.slice_full_load h c o p
  rw [load,g,← ground_eq]
  exact c.norm

theorem Boundary.slice_top (b : Boundary r w) (h : ChoiceAt r w x y)
    {k : Views r x} (f : Full r x k) : k ∈ sliceSources r w x y := by
  refine mem_filter.mpr ⟨mem_univ _,?_,Or.inr f.2⟩
  rw [upperSlice,upperAt,f.2,ite_eq_left h.other,kept,insert_erase h.head]
  exact b.top_positive
end
end Frankl
