import Stars.Rate

/-! Minimal spanning edge sets. The lower bound on the number of colorings
holds throughout the interval of supersets, so an omitted edge cannot have
two cubic endpoints. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

def Safe (s : Finset E) := ∀ u, s ⊆ u → G.mass univ ≤ G.mass u
lemma remove (s : Finset E) (p : G.Safe s) (x : V) (h : 4 ≤ (G.inc s x).card)
    (f : E) (hf : f ∈ G.inc s x) : G.Safe (s.erase f) := by
  intro u hu
  have su : s ⊆ insert f u := by
    intro i hi
    by_cases e : i=f
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (hu (mem_erase.mpr ⟨e,hi⟩))
  by_cases k : f ∈ u
  · rw [insert_eq_of_mem k] at su; exact p u su
  have t := G.sub_inc (i:=x) su
  simpa only [erase_insert k] using
    (p _ su).trans (G.deletion _ x (h.trans (card_le_card t)) f (t hf))

omit [Fintype E] [Fintype V] [DecidableEq E] in
lemma across (s : Finset E) (e : E) (he : e ∉ s)
    (x y : V) (ends : G.a e = x) (endb : G.b e = y)
    (f : E) (hf : f ∈ G.inc s x) : f ∉ G.inc s y := by
  rintro hy
  obtain ⟨k,hx⟩ := mem_filter.mp hf
  have h := (mem_filter.mp hy).2
  have ne : x ≠ y := ends ▸ endb ▸ G.loopless e
  apply he
  suffices f = e by rwa [← this]
  apply G.simple
  rw [ends,endb]
  rcases hx with l|l <;> rcases h with r|r
  · exact (ne (l.trans r.symm)).elim
  · rw [l,r]
  · rw [l,r,Set.pair_comm]
  · exact (ne (l.trans r.symm)).elim

theorem reduction : ∃ s, G.mass univ ≤ G.mass s ∧
    (∀ i, (G.inc s i).card ≤ 3) ∧
    ∀ e, e ∉ s → (G.inc s (G.a e)).card < 3 ∨ (G.inc s (G.b e)).card < 3 := by
  classical
  let T := univ.filter G.Safe
  have init : univ ∈ T := mem_filter.mpr ⟨mem_univ _,fun u h => by
    rw [show u = univ from (eq_univ_of_forall fun x => h (mem_univ x))]⟩
  obtain ⟨s,t,m⟩ := exists_min_image T Finset.card ⟨_,init⟩
  have ps := (mem_filter.mp t).2
  have cap (i) : (G.inc s i).card ≤ 3 := by
    by_contra! h
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (G.inc s i).card by omega)
    exact (not_le_of_gt (card_erase_lt_of_mem (mem_filter.mp hf).1))
      (m _ (mem_filter.mpr ⟨mem_univ _, G.remove s ps i h f hf⟩))
  refine ⟨s,ps s (Subset.refl _),cap,?_⟩
  intro e he
  by_contra! bad
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (G.inc s (G.a e)).card from lt_of_lt_of_le (by decide) bad.1)
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (G.inc s (G.b e)).card from lt_of_lt_of_le (by decide) bad.2)
  let u := insert e s
  have inc (v) (k : v = G.a e ∨ v = G.b e) :
      G.inc u v = insert e (G.inc s v) := by simp [inc,u,filter_insert,k]
  have add (v) (k : v = G.a e ∨ v = G.b e) :
      (G.inc u v).card = (G.inc s v).card+1 := by
    rw [inc v k,card_insert_of_not_mem (fun h : e ∈ G.inc s v => he (mem_filter.mp h).1)]
  have cut : G.Safe (u.erase f) := G.remove u (fun _ h => ps _ ((subset_insert _ _).trans h))
    _ (by rw [add (G.a e) (Or.inl rfl)]; omega) f (G.sub_inc (subset_insert _ _) _ hf)
  have no := G.across s e he _ _ rfl rfl f hf
  have fe : f ≠ e := ne_of_mem_of_not_mem (mem_filter.mp hf).1 he
  have skip : f ∉ G.inc u (G.b e) := by rw [inc _ (Or.inr rfl)]; simp [fe,no]
  have same : G.inc (u.erase f) (G.b e) = G.inc u (G.b e) := by
    ext z; by_cases eq : z = f
    · subst z; simp [skip,Host.inc] at skip ⊢; exact skip
    · simp [Host.inc,eq]
  have done' : G.Safe ((u.erase f).erase g) := G.remove _ cut (G.b e)
    (by rw [same,add _ (Or.inr rfl)];omega) g (by rw [same];exact G.sub_inc (subset_insert _ _) _ hg)
  have a := m _ (mem_filter.mpr ⟨mem_univ _,done'⟩)
  have b : g ∈ u.erase f := mem_erase.mpr ⟨ne_of_mem_of_not_mem hg no,
    mem_insert_of_mem (mem_filter.mp hg).1⟩
  have l : f ∈ u := mem_insert_of_mem (mem_filter.mp hf).1
  have cu : u.card = s.card+1 := card_insert_of_not_mem he
  rw [card_erase_of_mem b,card_erase_of_mem l,cu] at a
  have := card_pos.mpr (show s.Nonempty from ⟨f,(mem_filter.mp hf).1⟩)
  omega
end Stars.Host
