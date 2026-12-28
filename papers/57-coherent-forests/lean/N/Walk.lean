module
public import N.Span

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

def Good (G : Ends E V) (P : Set E) (x : E) (t : K) (f : E → K) :=
  Colors G P f ∧ Forest G (insert x (part P f t))

inductive Walk (G : Ends E V) (P : Set E) (f : E → K) : E → ℕ → K → Prop where
  | stop {a : E} {i : K} : a ∉ part P f i → Forest G (insert a (part P f i)) → Walk G P f a 0 i
  | step {a b : E} {i j : K} {n : ℕ} : a ∉ part P f i → b ∈ part P f i →
      Forest G (insert a (part P f i \ {b})) → Walk G P f b n j → Walk G P f a (n+1) i

variable [Finite E] [Finite V]

omit [Finite V] in
theorem parts [Fintype K] (D : Set E) (f : E → K) :
    ∑ i, (part D f i).ncard = D.ncard := by
  let _ := Fintype.ofFinite E
  simp_rw [←sumCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ D <;> simp [part,h]

theorem path [Fintype K] (u : Colors G P f) (z : y ∉ P) (w : Colors G (insert y P) g) :
    ∃ n i, Walk G P f y n i := by
  by_contra h
  let R := {a ∈ insert y P | ¬∃ n i, Walk G P f a n i}
  have q : y ∈ R := ⟨Or.inl rfl,h⟩
  have sub : R ⊆ insert y P := fun _ e => e.1
  have d (i : K) : (part R g i).ncard ≤ (part (R \ {y}) f i).ncard := by
    let I := part P f i
    let J := part (R \ {y}) f i
    have l : J ⊆ I := fun a e => ⟨e.1.1.1.resolve_left e.1.2,e.2⟩
    have j := sparse_sub (u i) l
    apply count_span G _ _ j (sparse_sub (w i) (fun _ a => ⟨sub a.1,a.2⟩))
    intro a ha
    have b : a ∈ R := ha.1
    by_cases p : a ∈ I
    · exact endpoints j ⟨⟨b,fun t => z ((show a = y from t) ▸ p.1)⟩,p.2⟩
    have r : ¬Forest G (insert a I) := fun e => b.2 ⟨0,i,.stop p e⟩
    obtain ⟨W,s,t,k⟩ := release (u i) r
    have m : occ G I W = occ G J W := by
      refine Subset.antisymm ?_ fun _ e => ⟨l e.1,e.2⟩
      intro c hc
      have y' : c ≠ y := fun e => z (e ▸ hc.1.1)
      have c' : c ∈ R := by
        refine ⟨Or.inr hc.1.1,?_⟩
        rintro ⟨n,j,v⟩
        exact b.2 ⟨n+1,i,.step p hc.1 (k _ hc) v⟩
      exact ⟨⟨⟨c',y'⟩,hc.1.2⟩,hc.2⟩
    exact ⟨W,s,by unfold Tight; rw [←m]; exact t⟩
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => d i)
  rw [parts,parts] at t
  have a := ncard_sdiff_singleton_add_one q
  omega
