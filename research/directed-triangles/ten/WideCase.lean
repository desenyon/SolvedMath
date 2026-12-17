import Labels

/-! A four-neighbor anchor when there is no sole successor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Tenth
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem nineLabels (k : Packed r) (x : V) (S : Finset V)
    (ss : S ⊆ firstNeighbors r x) (sz : S.card = 4) {u v i j : V}
    (hu : u ∈ neutral r x) (hv : v ∈ neutral r x) (uv : u ≠ v)
    (hi : i ∈ incoming r x) (hj : j ∈ incoming r x) (ij : i ≠ j) :
    (insert x (S ∪ {u,v} ∪ {i,j})).card = 9 := by
  have hn : ({u,v} : Finset V) ⊆ neutral r x := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have hp : ({i,j} : Finset V) ⊆ incoming r x := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have dn : Disjoint S ({u,v} : Finset V) :=
    disjoint_left.mpr fun _ a b => (mem_neutral.mp (hn b)).2.1 (mem_firstNeighbors.mp (ss a))
  have dp : Disjoint (S ∪ {u,v}) ({i,j} : Finset V) := by
    refine disjoint_left.mpr ?_
    intro t a b
    have e := mem_incoming.mp (hp b)
    rcases mem_union.mp a with s|z
    · exact k.oriented.asymmetric e (mem_firstNeighbors.mp (ss s))
    exact (mem_neutral.mp (hn z)).2.2 e
  have dx : x ∉ S ∪ {u,v} ∪ {i,j} := by
    intro t
    simp only [mem_union] at t
    rcases t with (a|a)|a
    · exact k.oriented.loopless x (mem_firstNeighbors.mp (ss a))
    · exact (mem_neutral.mp (hn a)).1 rfl
    exact k.oriented.loopless x (mem_incoming.mp (hp a))
  rw [card_insert_of_notMem dx,card_union_of_disjoint dp,card_union_of_disjoint dn,sz]
  simp [uv,ij]

theorem wide (k : Packed r) (n : Fintype.card V = 10)
    (none : ∀ x y, ¬Single r x y) : Nonempty Wide := by
  have f : Branches r := fun v => splitAt k v (none v)
  have g : Branches (rev r) := fun v =>
    splitAt k.reverse v (fun w s => none w v (s.flip k.reverse))
  obtain ⟨x,hx⟩ := Nine.hits k.reflects univ 3 (by rw [card_univ,n])
  have h4 : 4 ≤ (firstNeighbors r x).card := by simp at hx; omega
  obtain ⟨S,ss,sz⟩ := exists_subset_card_eq h4
  obtain ⟨a,b,c,d,m,ba,ca,cb,db,dc,sq⟩ := sort4 k S sz
  have ni := k.two_neutrals x
  have ii : 2 ≤ (incoming r x).card := minTwo k.reverse g x
  have := Triangle.partition k.oriented x
  obtain ⟨u,v,hu,hv,uv,vu,tailN⟩ := first2 k _ ni (by omega)
  obtain ⟨i,j,hi,hj,ij,ji,tailI⟩ := first2 k _ ii (by omega)
  let T := insert x (S ∪ {u,v} ∪ {i,j})
  have nt : T.card = 9 := nineLabels k x S ss sz hu hv uv hi hj ij
  obtain ⟨z,hz⟩ := card_eq_one.mp
    (show (univ \ T).card = 1 by rw [card_sdiff_of_subset (subset_univ _),card_univ,n,nt])
  have nz := (mem_sdiff.mp (show z ∈ univ \ T by rw [hz];simp)).2
  simp only [T,mem_insert,mem_union,mem_singleton,not_or] at nz
  let l : ℕ → V
    | 0 => x
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | 5 => z
    | 6 => u
    | 7 => v
    | 8 => i
    | _ => j
  have all (w) : w = x ∨ w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = z ∨
      w = u ∨ w = v ∨ w = i ∨ w = j := by
    have h : w ∈ T ∨ w = z := by
      by_cases e : w ∈ T
      · exact .inl e
      exact .inr (mem_singleton.mp (hz ▸ (mem_sdiff.mpr ⟨mem_univ _,e⟩ : w ∈ univ \ T)))
    simp only [T,m,mem_insert,mem_singleton,mem_union] at h
    rcases h with (e|((e|e|e|e)|(e|e))|(e|e))|e <;> simp [e]
  have out (t) (h : t ∈ S) := mem_firstNeighbors.mp (ss h)
  exact ⟨⟨⟨V,inferInstance,r,k,n,l,all⟩,f,g,
    out a (by simp [m]),out b (by simp [m]),out c (by simp [m]),out d (by simp [m]),
    mem_incoming.mp hi,mem_incoming.mp hj,hu,hv,ba,ca,cb,db,dc,vu,ji,sq,
    fun e => tailI z (mem_incoming.mpr e) nz.2.2.1 nz.2.2.2,
    fun h t => tailN z (mem_neutral.mpr ⟨nz.1,h,t⟩) nz.2.1.2.1 nz.2.1.2.2⟩⟩

end
end Triangle.Strict.Tenth
