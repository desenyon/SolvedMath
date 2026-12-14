import Stars.Packing
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)
open scoped Classical in
def exceptions := univ.filter (fun i => ¬covered (G.nb univ) i)

def light (s : Finset E) := univ.filter (fun i => (G.inc s i).card < 3)
def thin (s : Finset E) := univ.filter (fun i => (G.nb (G.core s) i).card < 3)

omit [Fintype E] [Fintype V] [DecidableEq E] in
lemma no_loop (s : Finset E) (i : V) : i ∉ G.nb s i := by
  intro h
  obtain ⟨e,he,r⟩ := mem_image.mp h
  rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [other,(G.loopless e).symm,G.loopless e] at r

omit [DecidableEq E] in
lemma local_same (s : Finset E) (cap : ∀ i, (G.inc s i).card ≤ 3)
    (red : ∀ e, e ∉ s → (G.inc s (G.a e)).card < 3 ∨ (G.inc s (G.b e)).card < 3)
    (i : V) (outside : i ∉ near (G.nb univ) (G.light s)) :
    G.nb univ i = G.nb (G.core s) i := by
  have h := far (fun j k => G.neigh_symm univ j k) outside
  have cub (j) (hj : j ∉ G.light s) : (G.inc s j).card = 3 := by
    simp [light] at hj;exact le_antisymm (cap j) hj
  apply congrArg (Finset.image (G.other i))
  apply Subset.antisymm _ (G.sub_inc (subset_univ _) i)
  intro e he
  have other_full := cub _ (h.2 _ (mem_image_of_mem _ he))
  have cen := cub i h.1
  have both : (G.inc s (G.a e)).card = 3 ∧ (G.inc s (G.b e)).card = 3 := by
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact ⟨cen,by simpa [other] using other_full⟩
    · exact ⟨by simpa [other,(G.loopless e).symm] using other_full,cen⟩
  have es : e ∈ s := by
    by_contra k; have t := red e k;omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨es,both⟩,(mem_filter.mp he).2⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma core_cap (s : Finset E) (cap : ∀ i, (G.inc s i).card ≤ 3) (i) :
    (G.nb (G.core s) i).card ≤ 3 :=
  (G.nb_le _ _).trans ((card_le_card (G.sub_inc (filter_subset _ _) i)).trans (cap i))

omit [DecidableEq E] in
lemma charge (s : Finset E) (cap : ∀ i, (G.inc s i).card ≤ 3)
    (red : ∀ e, e ∉ s → (G.inc s (G.a e)).card < 3 ∨ (G.inc s (G.b e)).card < 3)
    (bound : ∀ i, (G.inc univ i).card ≤ 4) :
    ∃ S, packing (G.nb (G.core s)) S ∧ G.exceptions.card ≤
        80 * (G.light s).card + 4 * (G.thin s).card + 7 * S.card := by
  classical
  let L := G.nb (G.core s)
  have d := G.core_cap s cap
  have sy (i j) : i ∈ L j → j ∈ L i := G.neigh_symm _ i j
  obtain ⟨S,p,T,z,sat⟩ := choose_packing L d sy
  let Q := near (G.nb univ) (G.light s)
  have q : Q.card ≤ (G.light s).card * 5 :=
    near_bound _ _ 4 (fun i => (G.nb_le _ _).trans (bound i))
  have a := near_bound L Q 3 d
  have b := near_bound L (near L Q) 3 d
  have c := near_bound L (G.thin s) 3 d
  have short (j) (hj : j ∉ G.thin s) : (L j).card = 3 := by
    simp [thin] at hj;exact le_antisymm (d j) hj
  let X := near L (near L Q)
  let Y := near L (G.thin s)
  have sub : G.exceptions ⊆ (X ∪ Y) ∪ T := by
    intro i hi
    by_contra k
    simp only [mem_union,not_or] at k
    exact (mem_filter.mp hi).2 (recognize L (G.nb univ) d sy (G.no_loop _)
      _ Q short (G.local_same s cap red) i k.1.2 k.1.1 (fun r => k.2 (sat i r)))
  refine ⟨S,p,?_⟩
  have v := (card_le_card sub).trans (card_union_le (X ∪ Y) T)
  have y := card_union_le X Y
  unfold X Y at v y
  omega
end Stars.Host
