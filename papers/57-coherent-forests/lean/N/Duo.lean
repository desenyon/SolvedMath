module
public import N.Walk

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

def Duo (P : Set E) (f : E → K) (t i : K) := part P f t ∪ part P f i

def Works (G : Ends E V) (P : Set E) (x y : E) (K : Type) :=
  ∃ g : E → K, Colors G (insert x P) g ∧ Colors G (insert y P) g

def paint (f : E → K) (t i : K) (H : Set E) (p : E → Bool) (b : Bool) (e : E) : K :=
  if e ∈ H then (if p e = b then t else i) else f e

theorem memDuo : a ∈ Duo P f t i ↔ a ∈ P ∧ (f a = t ∨ f a = i) := by
  simp only [Duo,mem_union,part,mem_ofPred_eq]
  tauto

theorem paint_inside {H : Set E} {p : E → Bool} {d : Bool} (h : a ∈ H) (l : t ≠ i) :
    (paint f t i H p d a = t ↔ p a = d) ∧
    (paint f t i H p d a = i ↔ p a = !d) ∧
    (paint f t i H p d a = t ∨ paint f t i H p d a = i) := by
  simp only [paint,ite_eq_left h]
  cases d <;> cases p a <;> simp [l,l.symm]

theorem paint_other {H : Set E} {p : E → Bool} {d : Bool} (l : t ≠ i)
    (s : j ≠ t) (u : j ≠ i) (z : ∀ a ∈ P, a ∈ H → f a = t ∨ f a = i) :
    part P (paint f t i H p d) j = part P f j := by
  ext a
  simp only [part,mem_ofPred_eq]
  by_cases h : a ∈ H
  · have e := (paint_inside (f := f) (p := p) (d := d) h l).2.2
    grind
  simp [paint,h]

variable [Finite E] [Finite V]

omit [Finite V] in
theorem addCounts (X Y : Set E) (s : Disjoint X Y) (G : Ends E V) (W : Set V) :
    (occ G (X ∪ Y) W).ncard = (occ G X W).ncard + (occ G Y W).ncard := by
  rw [show occ G (X ∪ Y) W = occ G X W ∪ occ G Y W by
    ext; simp only [occ,mem_ofPred_eq,mem_union]; tauto]
  exact join (s.mono occ_sub occ_sub)

omit [Finite V] in
theorem two (h : Forest G X) (k : Forest G Y) (s : Disjoint X Y) : Sparse G 2 (X ∪ Y) := by
  intro W w
  rw [addCounts _ _ s]
  have l := forest h w
  have r := forest k w
  omega

theorem finish (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P) (l : t ≠ i)
    (v : Sparse G 2 (insert y (Duo P f t i))) : Works G P x y K := by
  let D := Duo P f t i
  have a : Sparse G 2 (insert x D) := by
    unfold D Duo
    rw [←insert_union]
    exact two d.2 (d.1 i) (by
      apply disjoint_left.mpr
      intro e he h
      rcases he with rfl|k
      · exact z h.1
      exact l (k.2.symm.trans h.2))
  obtain ⟨p,h,k⟩ := pair G _ _ (show Near (insert x D) (insert y D) by
    unfold Near Set.Subsingleton; grind) a v
  let H := insert x (insert y D)
  let g := paint f t i H p true
  have q (e) (b : e ∈ H) := paint_inside (f := f) (p := p) (d := true) b l
  have aux (e) (b : e ∈ H) (w : Colors G (insert e D) p) :
      Colors G (insert e P) g := by
    intro j
    have m (c) (r : c ∈ insert e P) (o : g c = t ∨ g c = i) :
        c ∈ insert e D ∧ c ∈ H := by
      rcases r with rfl|k
      · exact ⟨Or.inl rfl,b⟩
      have n : c ∈ D := by
        by_cases y' : c ∈ H
        · have : c = x ∨ c = y ∨ c ∈ D := y'
          grind
        exact memDuo.mpr ⟨k,by simpa only [g,paint,ite_eq_right y'] using o⟩
      exact ⟨Or.inr n,Or.inr (Or.inr n)⟩
    by_cases jt : j = t
    · subst j
      apply sparse_sub (w true)
      intro c k
      obtain ⟨r,n⟩ := m c k.1 (Or.inl k.2)
      exact ⟨r,(q c n).1.mp k.2⟩
    by_cases ji : j = i
    · subst j
      apply sparse_sub (w false)
      intro c k
      obtain ⟨r,n⟩ := m c k.1 (Or.inr k.2)
      exact ⟨r,(q c n).2.1.mp k.2⟩
    apply sparse_sub (d.1 j)
    intro c r
    have s : c ∉ H := by
      intro n
      have o := (q c n).2.2
      change g c = t ∨ g c = i at o
      have := r.2
      grind
    exact ⟨r.1.resolve_left (fun he => s (he.symm ▸ b)),by simpa [g,paint,s] using r.2⟩
  exact ⟨g,aux x (Or.inl rfl) h,aux y (Or.inr (Or.inl rfl)) k⟩
