module
public import N.Graph

@[expose] public section
namespace Paint
open Set Matroid

abbrev Row (α : Type) := α → Finset ℕ
variable {α : Type}

def part (p : Row α) (j : ℕ) : Set α := {x | j ∈ p x}

structure Plan (M : Matroid α) (q : ℕ) (m : α → ℕ) (F p : Row α) : Prop where
  frozen : ∀ x, F x ⊆ p x
  count : ∀ x, (p x).card = m x
  bound : ∀ x, ∀ j ∈ p x, j < q
  good : ∀ j, M.Indep (part p j)

def free (F p : Row α) (x : α) (j : ℕ) : Prop := j ∈ p x ∧ j ∉ F x

def rest (p : Row α) (u : α → ℕ) (x : α) := part p (u x) \ {x}

def edge (M : Matroid α) (p : Row α) (u : α → ℕ) (A : Set α) (x y : α) : Prop :=
  x ∈ A ∧ y ∈ A ∧ u x ∉ p y ∧ M.Indep (insert y (rest p u x))

variable {M : Matroid α} {q : ℕ} {m : α → ℕ} {F p : Row α} {u : α → ℕ} {A : Set α}

theorem blocked (hp : Plan M q m F p) (hu : ∀ x ∈ A, free F p x (u x))
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x)
    (b : ¬ edge M p u A x y) : y ∈ M.closure (rest p u x) := by
  by_contra out
  have hi : M.Indep (rest p u x) := (hp.good _).subset sdiff_subset
  have he : y ∈ M.E := (hp.good (u y)).subset_ground (hu y hy).1
  exact b ⟨hx,hy,fun e => out (M.mem_closure_of_mem (X := rest p u x) ⟨e,ne⟩
    hi.subset_ground),hi.insert_indep_iff.mpr (.inl ⟨he,out⟩)⟩

theorem obstruction [Fintype α] (hp : Plan M q m F p) (hu : ∀ x ∈ A, free F p x (u x))
    (bad : ¬ M.Indep A) : ∃ S f, Move (edge M p u A) S f := by
  have sub : A ⊆ M.E := fun x hx => (hp.good (u x)).subset_ground (hu x hx).1
  obtain ⟨C,sc,hc⟩ := (dep_iff.mpr ⟨bad,sub⟩).exists_isCircuit_subset
  apply live_move (fun x a => a.2.2.1 (hu x a.1).1)
  refine ⟨C,hc.nonempty,?_⟩
  intro x hx
  by_contra no
  have hh : C \ {x} ⊆ M.closure (rest p u x) := fun y hy =>
    blocked hp hu (sc hx) (sc hy.1) hy.2 (fun a => no ⟨y,hy.1,a⟩)
  exact (hp.good (u x)).notMem_closure_sdiff_of_mem (e := x) (hu x (sc hx)).1
    (closure_subset_closure_of_subset_closure hh (hc.mem_closure_sdiff_singleton_of_mem hx))

open scoped Classical in
noncomputable def shift (p : Row α) (u : α → ℕ) (S : Set α) (f : Equiv.Perm α) : Row α :=
  fun x => if x ∈ S then insert (u (f x)) ((p x).erase (u x)) else p x

variable {S : Set α} {f : Equiv.Perm α}

theorem shifted (hp : Plan M q m F p) (hu : ∀ x ∈ A, free F p x (u x))
    (v : Move (edge M p u A) S f) : Plan M q m F (shift p u S f) := by
  classical
  constructor
  · intro x j hj
    by_cases hx : x ∈ S
    · rw [shift,ite_eq_left hx]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,hp.frozen x hj⟩)
      exact fun e => (hu x (v.edge x hx).2.1).2 (e ▸ hj)
    simpa [shift,hx] using hp.frozen x hj
  · intro x
    by_cases hx : x ∈ S
    · have e := v.edge x hx
      rw [shift,ite_eq_left hx,Finset.card_insert_of_notMem (fun h => e.2.2.1
        (Finset.mem_erase.mp h).2), Finset.card_erase_add_one (hu x e.2.1).1,hp.count]
    simp [shift,hx,hp.count]
  · intro x j hj
    by_cases hx : x ∈ S
    · rw [shift,ite_eq_left hx,Finset.mem_insert] at hj
      rcases hj with rfl|old
      · exact hp.bound _ _ (hu _ (v.edge x hx).1).1
      exact hp.bound _ _ (Finset.mem_erase.mp old).2
    exact hp.bound _ _ (by simpa [shift,hx] using hj : j ∈ p x)
  intro j
  have classify (z : α) (hz : z ∈ part (shift p u S f) j) :
      (z ∈ S ∧ j = u (f z)) ∨ (j ∈ p z ∧ (z ∈ S → j ≠ u z)) := by
    change j ∈ shift p u S f z at hz
    by_cases zs : z ∈ S
    · simp [shift,zs] at hz
      exact hz.elim (fun h => .inl ⟨zs,h⟩) (fun h => .inr ⟨h.2,fun _ => h.1⟩)
    exact .inr ⟨by simpa [shift,zs] using hz,fun h => (zs h).elim⟩
  have sub : part (shift p u S f) j ⊆ M.E := by
    intro z hz
    rcases classify z hz with ⟨zs,_⟩|⟨old,_⟩
    · exact (hp.good (u z)).subset_ground (hu z (v.edge z zs).2.1).1
    exact (hp.good j).subset_ground old
  refine (indep_iff_forall_subset_not_isCircuit sub).mpr ?_
  intro C sc hc
  by_cases hit : ∃ y ∈ C, y ∈ S ∧ j = u (f y)
  · obtain ⟨y,hy,ys,rfl⟩ := hit
    have a := v.edge y ys
    have out : y ∉ M.closure (rest p u (f y)) :=
      ((show M.Indep (rest p u (f y)) from (hp.good _).subset sdiff_subset).insert_indep_iff.mp
        a.2.2.2).resolve_right (fun e => a.2.2.1 e.1) |>.2
    apply out
    refine closure_subset_closure_of_subset_closure ?_ (hc.mem_closure_sdiff_singleton_of_mem hy)
    intro z hz
    rcases classify z (sc hz.1) with ⟨zs,eq⟩|⟨old,ne⟩
    · have b := v.edge z zs
      apply blocked hp hu a.1 b.2.1 _ (fun e => hz.2 (v.unique y ys z zs e))
      intro h
      exact b.2.2.1 (by rw [← eq,← h]; exact (hu z b.2.1).1)
    refine M.mem_closure_of_mem (X := rest p u (f y)) ⟨old,?_⟩
      ((hp.good _).subset sdiff_subset).subset_ground
    intro he
    have he' : z = f y := he
    subst z
    exact ne (v.inside y ys) rfl
  apply hc.not_indep
  apply (hp.good j).subset
  intro z hz
  exact ((classify z (sc hz)).resolve_left (fun h => hit ⟨z,hz,h⟩)).1

theorem minimum_indep [Fintype α] (hp : Plan M q m F p) (hu : ∀ x ∈ A, free F p x (u x))
    (least : ∀ x ∈ A, ∀ p', Plan M q m F p' → ∀ j, free F p' x j → u x ≤ j) :
    M.Indep A := by
  classical
  by_contra bad
  obtain ⟨T,g,v⟩ := obstruction hp hu bad
  obtain ⟨z,hz⟩ := v.some
  obtain ⟨y,hy,top⟩ := Finset.exists_max_image T.toFinset u
    ⟨z,Set.mem_toFinset.mpr hz⟩
  have ys := Set.mem_toFinset.mp hy
  have a := v.edge y ys
  have hh := top (g y) (Set.mem_toFinset.mpr (v.inside y ys))
  have lo : u y ≤ u (g y) := least y a.2.1 _ (shifted hp hu v) _
    ⟨by simp [shift,ys],fun h => a.2.2.1 (hp.frozen y h)⟩
  exact a.2.2.1 (by rw [le_antisymm hh lo]; exact (hu y a.2.1).1)

end Paint
