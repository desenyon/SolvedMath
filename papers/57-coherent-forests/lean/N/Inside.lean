module
public import N.Glue

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

variable [Finite E] [Finite V]

omit [Finite V] in
theorem forced {H : Set E} {p : E → Bool} (y0 : y ∉ H) (w : In G y W)
    (h : Tight G 2 H W) (d : Colors G H p)
    (r : Colors G (insert y (H \ {a})) p) : p a = p y := by
  let A := part H p (p y)
  let B := part H p (!p y)
  have e : H = A ∪ B := by
    ext x
    simp only [A,B,part,mem_union,mem_ofPred_eq]
    cases p x <;> cases p y <;> simp
  have k : Disjoint A B := disjoint_left.mpr fun _ u v => by
    have t := u.2.symm.trans v.2
    cases z : p y <;> rw [z] at t <;> contradiction
  have g := forest (d (!p y)) (inside w)
  have b : Tight G 1 A W := by
    have f := forest (d (p y)) (inside w)
    change (occ G A W).ncard + 1 ≤ _ at f
    change (occ G B W).ncard + 1 ≤ _ at g
    unfold Tight at h ⊢
    rw [e,addCounts A B k] at h
    omega
  by_contra ne
  apply forbid b w (fun u => y0 u.1)
  apply sparse_sub (r (p y))
  rintro x (rfl|i)
  · exact ⟨Or.inl rfl,rfl⟩
  exact ⟨Or.inr ⟨i.1,fun q => ne ((show x = a from q) ▸ i.2)⟩,i.2⟩

theorem internal (d : Good G P x t f) (u : y ∉ P)
    (c : Core G P f t i y W) (a0 : a ∈ occ G (Duo P f t i) W) :
    let H := occ G (Duo P f t i) W
    ∃ p : E → Bool, Colors G H p ∧
      Forest G (insert y (part H p (p a) \ {a})) := by
  let H := occ G (Duo P f t i) W
  have z : y ∉ H := fun v => u (memDuo.mp v.1).1
  have s : Sparse G 2 H := sparse_sub (two (d.1 t) (d.1 i)
    (disjoint_left.mpr fun _ l r => c.diff (l.2.symm.trans r.2))) occ_sub
  have h : Near H (insert y (H \ {a})) := by unfold Near Set.Subsingleton; grind
  obtain ⟨p,l,r⟩ := pair G _ _ h s (c.drop a a0)
  have j : Tight G 2 H W := by
    unfold H Tight
    rw [occ_occ,inter_self]
    exact c.total
  have q := forced z c.entry j l r
  refine ⟨p,l,sparse_sub (r (p y)) ?_⟩
  rintro e (rfl|o)
  · exact ⟨Or.inl rfl,rfl⟩
  exact ⟨Or.inr ⟨o.1.1,o.2⟩,o.1.2.trans q⟩
