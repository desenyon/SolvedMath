import Independent.Threshold

/-! The common predecessor comes from growth by one vertex. Its
neighborhood gives a common successor by a count at that predecessor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ} {x y p : V}

theorem shared_parent [DecidableEq V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hc : Irreducible r) (hxy : x ≠ y) (hl : Low r d ⊆ {x,y}) :
    ∃ p, p ∉ ({x,y} : Finset V) ∧ r p x ∧ r p y := by
  let : Nonempty V := ⟨x⟩
  have hd := d_ge_two hr ht hn ho
  have hsize : (#({x,y} : Finset V)) = 2 := by simp [hxy]
  have hproper : ({x,y} : Finset V) ≠ univ := by
    intro he
    rw [he,card_univ] at hsize
    have := partition hr x
    have := ho x
    omega
  obtain ⟨p,hp,a,ha,b,hb,hab,hpa,hpb⟩ := growth hr ht hn ho (.inl hc)
    {x,y} hl hsize.ge hproper
  refine ⟨p,hp,?_⟩
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first
    | exact False.elim (hab rfl)
    | exact ⟨hpa,hpb⟩
    | exact ⟨hpb,hpa⟩

theorem shared_children [DecidableEq V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : d ≤ (incoming r p).card) (hpx : r p x) (hpy : r p y)
    (hxy : x ≠ y) (hx : ¬r x y) (hy : ¬r y x) :
    3 ≤ (firstNeighbors r x ∩ firstNeighbors r y).card := by
  let S := firstNeighbors r x ∪ firstNeighbors r y
  let P := firstNeighbors r p ∪ neutral r p
  have hsub : insert x (insert y S) ⊆ P := by
    refine insert_subset (mem_union.mpr (.inl (mem_firstNeighbors.mpr hpx))) ?_
    refine insert_subset (mem_union.mpr (.inl (mem_firstNeighbors.mpr hpy))) ?_
    intro a ha
    apply mem_union.mpr
    rcases mem_union.mp ha with h|h
    · exact (two_steps hr ht hpx (mem_firstNeighbors.mp h)).imp_left mem_firstNeighbors.mpr
    exact (two_steps hr ht hpy (mem_firstNeighbors.mp h)).imp_left mem_firstNeighbors.mpr
  have hh := (card_le_card hsub).trans (card_union_le (firstNeighbors r p) (neutral r p))
  rw [card_insert_of_notMem (by simp [S,hr.loopless,hxy,hy]),
    card_insert_of_notMem (by simp [S,hr.loopless,hx])] at hh
  have := partition hr p
  have := ho x
  have := ho y
  have := card_union_add_card_inter (firstNeighbors r x) (firstNeighbors r y)
  unfold S at hh
  omega

/-- At order at most 3d, a minimum outdegree of d forces a triangle if
all indegrees are at least d-2 and the only possible exceptions to d
are two specified distinct vertices with no arc in either direction. -/
theorem two_nonadjacent (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : x ≠ y) (hx : ¬r x y) (hy : ¬r y x)
    (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card) :
    HasTriangle r := by
  classical
  let : Nonempty V := ⟨x⟩
  by_contra ht
  have hc := connected_two_below hr ht hn ho hi
  have hlow : Low r d ⊆ {x,y} := by
    intro u hu
    by_contra hno
    simp only [mem_insert,mem_singleton,not_or] at hno
    exact Nat.not_le.mpr (mem_low.mp hu) (hl u hno.1 hno.2)
  obtain ⟨p,hp,hpx,hpy⟩ := shared_parent hr ht hn ho hc hxy hlow
  have hi' : d ≤ (incoming r p).card := le_of_not_gt fun h => hp (hlow (mem_low.mpr h))
  have hs := shared_children hr ht hn ho hi' hpx hpy hxy hx hy
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hs)
  obtain ⟨hxz,hyz⟩ := mem_inter.mp hz
  have hk : IndependentSet r {x,y} := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first
      | exact hr.loopless _
      | exact hx
      | exact hy
  have hfeed : Feeds r {x,y} p := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hpx
    exact hpy
  have hrec : Receives r {x,y} z := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_firstNeighbors.mp hxz
    exact mem_firstNeighbors.mp hyz
  exact ht (independent_threshold hr hn ho hi hlow ⟨x,by simp⟩ hk hfeed hrec)

/-- Adjacency is allowed here. An exception with as many successors as
non-neighbors cannot be paired with a single more deficient vertex. -/
theorem weak_partner (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : x ≠ y) (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card) :
    (firstNeighbors r y).card < (neutral r y).card := by
  classical
  let : Nonempty V := ⟨x⟩
  have hc := connected_two_below hr ht hn ho hi
  have hlow : Low r d ⊆ {x,y} := by
    intro u hu
    by_contra hno
    simp only [mem_insert,mem_singleton,not_or] at hno
    exact Nat.not_le.mpr (mem_low.mp hu) (hl u hno.1 hno.2)
  obtain ⟨p,hp,hpx,hpy⟩ := shared_parent hr ht hn ho hc hxy hlow
  have hi' : d ≤ (incoming r p).card := le_of_not_gt fun h => hp (hlow (mem_low.mpr h))
  have hsub : firstNeighbors r x ∪ firstNeighbors r y ⊆ firstNeighbors r p ∪ neutral r p := by
    intro a ha
    apply mem_union.mpr
    rcases mem_union.mp ha with h|h
    · exact (two_steps hr ht hpx (mem_firstNeighbors.mp h)).imp_left mem_firstNeighbors.mpr
    exact (two_steps hr ht hpy (mem_firstNeighbors.mp h)).imp_left mem_firstNeighbors.mpr
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have hpos : 0 < (firstNeighbors r x ∩ firstNeighbors r y).card := by
    have := partition hr p
    have := ho x
    have := ho y
    have := card_union_add_card_inter (firstNeighbors r x) (firstNeighbors r y)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  obtain ⟨hxz,hyz⟩ := mem_inter.mp hz
  have hd := d_ge_two hr ht hn ho
  by_contra h
  apply ht
  apply independent_triangle (K := {x}) (p := p) (z := z) hr hc
    (fun u => lt_of_lt_of_le (by omega) (ho u)) (singleton_nonempty x)
  · simpa [IndependentSet] using hr.loopless x
  · simpa [Feeds] using hpx
  · simpa [Receives] using mem_firstNeighbors.mp hxz
  · intro u _
    have := partition hr u
    have := ho u
    have := hi u
    omega
  intro u hu
  by_cases he : u = y
  · subst u
    exact .inr ⟨le_of_not_gt h,mem_firstNeighbors.mp hyz⟩
  left
  have := hl u (fun h => hu (mem_singleton.mpr h)) he
  have := partition hr u
  have := ho u
  omega

/-- Any surviving pair must be adjacent and attain both exact degree
conditions at the boundary order. -/
theorem pair_rigidity (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : x ≠ y) (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card) :
    Fintype.card V = 3*d ∧ (r x y ∨ r y x) ∧
      (firstNeighbors r x).card = d ∧ (incoming r x).card + 2 = d ∧
      (firstNeighbors r y).card = d ∧ (incoming r y).card + 2 = d := by
  have he : r x y ∨ r y x :=
    or_iff_not_imp_left.mpr fun hx => by
      by_contra hy
      exact ht (two_nonadjacent hr hn ho hi hxy hx hy hl)
  have := weak_partner hr ht hn ho hi hxy hl
  have := weak_partner hr ht hn ho hi hxy.symm (fun u a b => hl u b a)
  have := partition hr x
  have := partition hr y
  have := ho x
  have := ho y
  have := hi x
  have := hi y
  exact ⟨by omega,he,by omega,by omega,by omega,by omega⟩

/-- In the remaining case every absent adjacency at either exception is
blocked in both directions by a length-two path. -/
theorem blocked_arc (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : x ≠ y) (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card)
    {a b : V} (hab : b ∈ neutral r a) (hx : a = x ∨ b = x) :
    ∃ w, r b w ∧ r w a := by
  classical
  obtain ⟨hne,hnab,hnba⟩ := mem_neutral.mp hab
  let s : V → V → Prop := fun u v => r u v ∨ (u = a ∧ v = b)
  have hs : IsOriented s := by
    apply IsOriented.of_asymmetric
    rintro u v (h|⟨rfl,rfl⟩) (h'|⟨he,hf⟩)
    · exact hr.asymmetric h h'
    · exact hnba (by subst a b;exact h)
    · exact hnba h'
    · exact hne he
  by_contra hno
  have hts : ¬HasTriangle s := by
    rintro ⟨i,j,k,hij,hjk,hki⟩
    have old {u v w : V} (huv : s u v) (hvw : s v w) (hwu : s w u) : r u v := by
      rcases huv with h|⟨rfl,rfl⟩
      · exact h
      exact False.elim (hno ⟨w,hvw.resolve_right (fun h => hne h.1),
        hwu.resolve_right (fun h => hne h.2.symm)⟩)
    exact ht ⟨i,j,k,old hij hjk hki,old hjk hki hij,old hki hij hjk⟩
  have hso (u : V) : firstNeighbors r u ⊆ firstNeighbors s u :=
    fun _ h => mem_firstNeighbors.mpr (.inl (mem_firstNeighbors.mp h))
  have hsi (u : V) : incoming r u ⊆ incoming s u :=
    fun _ h => mem_incoming.mpr (.inl (mem_incoming.mp h))
  have hinc (u : V) := card_le_card (hsi u)
  obtain ⟨_,_,h₁,h₂,_⟩ := pair_rigidity hr ht hn ho hi hxy hl
  obtain ⟨_,_,h₃,h₄,_⟩ := pair_rigidity hs hts hn
    (fun u => (ho u).trans (card_le_card (hso u)))
    (fun u => (hi u).trans (Nat.add_le_add_right (hinc u) 2)) hxy
    (fun u hu hv => (hl u hu hv).trans (hinc u))
  have hab' : s a b := .inr ⟨rfl,rfl⟩
  rcases hx with rfl|rfl
  · have he := eq_of_subset_of_card_le (hso a) (h₃.trans h₁.symm).le
    exact hnab (mem_firstNeighbors.mp (he.symm ▸ mem_firstNeighbors.mpr hab'))
  have he := eq_of_subset_of_card_le (hsi b) (by omega)
  exact hnab (mem_incoming.mp (he.symm ▸ mem_incoming.mpr hab'))

theorem saturated_pair (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2)
    (hxy : x ≠ y) (hl : ∀ u, u ≠ x → u ≠ y → d ≤ (incoming r u).card)
    {v : V} (hv : v ∈ neutral r x) :
    (∃ w, r x w ∧ r w v) ∧ (∃ w, r v w ∧ r w x) := by
  obtain ⟨hne,h₁,h₂⟩ := mem_neutral.mp hv
  exact ⟨blocked_arc hr ht hn ho hi hxy hl (mem_neutral.mpr ⟨hne.symm,h₂,h₁⟩) (.inr rfl),
    blocked_arc hr ht hn ho hi hxy hl hv (.inl rfl)⟩

end
end Triangle
