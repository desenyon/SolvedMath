module
public import N.Red

@[expose] public section
noncomputable section
namespace Lift

theorem flipped (s : Bool) : bit (!s) + bit s = 1 := by cases s <;> decide

theorem flip_sum (t : Pattern) (h : parity t = 0) (u : Pattern)
    (v : ∑ i, (bit (u i) + bit (t i)) = 1) : parity u = 1 := by
  rw [Finset.sum_add_distrib] at v
  change parity u + parity t = 1 at v
  simpa [h] using v

theorem two : ∀ a : F, a ≠ 1 → a = 0 := by decide

theorem blue {R : Set E} (h : ∀ m, (mat m).Indep R) (e : none ∈ R) (b : Bool) :
    ∃ t : Pattern, parity t = 1 ∧ ∀ i, some (b,i,t i) ∉ R := by
  choose t ht using missing h e b
  by_cases v : parity t = 1
  · exact ⟨t,v,ht⟩
  have q := two _ v
  have a : parity (fun i => !t i) = 1 :=
    flip_sum t q _ (by simp only [Fin.sum_univ_three,flipped,twice,zero_add])
  obtain ⟨j,r⟩ := not_red h e b _ a
  let u : Pattern := fun i => if i = j then !t i else t i
  refine ⟨u,flip_sum t q _ ?_,?_⟩
  · rw [Finset.sum_eq_single j]
    · simp [u,flipped]
    · intro i _ ij
      simp [u,ij,twice]
    simp
  intro i
  by_cases z : i = j
  · subst i
    simpa [u] using r
  simpa [u,z] using ht i

theorem obstruction {R B : Set E} (h : ∀ m, (mat m).Indep R) (g : (mat false).Indep B)
    (e : none ∈ R) (cover : ∀ x, x ∈ R ∨ x ∈ B) : False := by
  choose t ht a using blue h e
  let f : E → F
    | none => 0
    | some (b,y) => line (t b) y
  have o : ∀ x, x ∉ B → f x = 0 := by
    rintro (_ | ⟨b,i,s⟩) u
    · rfl
    have v : s ≠ t b i := by
      intro v
      subst s
      exact a b i ((cover _).resolve_right u)
    simp [f,line,v]
  have r : (∑ x, f x • col false x) = 0 := by
    apply (relation false f).mpr
    refine ⟨fun b => (line_rel _ (ht b)).1,?_⟩
    change (0 : F) + (cost false (line (t true)) + cost false (line (t false))) = 0
    rw [(line_rel _ (ht true)).2,(line_rel _ (ht false)).2,twice,zero_add]
  have z := kernel.mp g f o r (some (true,0,t true 0))
  simp [f,line] at z

theorem no_pair {R B : Set E} (h : ∀ m, (mat m).Indep R) (g : ∀ m, (mat m).Indep B)
    (cover : ∀ x, x ∈ R ∨ x ∈ B) : False := by
  rcases cover none with e|e
  · exact obstruction h (g false) e cover
  exact obstruction g (h false) e (fun x => (cover x).symm)
