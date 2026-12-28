module
public import N.Split

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {L : Ends E V} {R : Set E} {f g : E → Bool}

def Lifts (G L : Ends E V) (D R : Set E) (v : V) (g f : E → Bool) :=
  ∀ (u w : E), u ∈ D → w ∈ D → hit G v u → hit G v w → u ≠ w → g u = g w →
    ∀ W : Set V, tip G v u ∈ W → tip G v w ∈ W →
      u ∈ occ L (part R f (g u)) W ∨ w ∈ occ L (part R f (g w)) W

variable [Finite E] [Finite V]

theorem lift (p : Sparse G 2 D) (h : Colors L R f)
    (q : ∀ e ∈ D, ¬hit G v e → e ∈ R ∧ L e = G e ∧ g e = f e)
    (j : Lifts G L D R v g f) : Colors G D g := by
  intro i U u
  let W := U \ {v}
  let A := occ G (part D g i) U
  let B := occ L (part R f i) W
  change A.ncard + 1 ≤ 1 * U.ncard
  rw [one_mul]
  have e (x) (a : x ∈ A \ B) : hit G v x := by
    by_contra k
    obtain ⟨b,c,d⟩ := q x a.1.1.1 k
    apply a.2
    refine ⟨⟨b,d.symm.trans a.1.1.2⟩,?_⟩
    have y := a.1.2
    unfold hit at k
    unfold In at y ⊢
    rw [c]
    exact ⟨⟨y.1,fun n => k (Or.inl n)⟩,⟨y.2,fun n => k (Or.inr n)⟩⟩
  by_cases z : (A \ B).Nonempty
  · obtain ⟨x,hx⟩ := z
    have t := (ends (e x hx) U).mp hx.1.2
    have r (y) (hy : y ∈ A \ B) : tip G v y ∈ W :=
      ⟨((ends (e y hy) U).mp hy.1.2).2,away p hy.1.1.1⟩
    have one : (A \ B).ncard ≤ 1 := by
      apply (ncard_le_one (by toFinite_tac)).mpr
      intro a ha b hb
      by_contra n
      have w := j a b ha.1.1.1 hb.1.1.1 (e _ ha) (e _ hb) n
        (ha.1.1.2.trans hb.1.1.2.symm) W (r a ha) (r b hb)
      rw [ha.1.1.2,hb.1.1.2] at w
      exact w.elim ha.2 hb.2
    have b := forest (h i) (show W.Nonempty from ⟨_,r x hx⟩)
    change B.ncard + 1 ≤ W.ncard at b
    have l := splitCount A B
    have k : (A ∩ B).ncard ≤ B.ncard := ncard_le_ncard inter_subset_right
    have m : W.ncard + 1 = U.ncard := ncard_sdiff_singleton_add_one t.1
    omega
  by_cases w : W.Nonempty
  · have t : A ⊆ B := fun x a => by_contra fun b => z ⟨x,a,b⟩
    exact (Nat.add_le_add_right (ncard_le_ncard t) _).trans
      ((forest (h i) w).trans (ncard_le_ncard sdiff_subset))
  have a : A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have r := distinct p hx.1.1
    have b : (G x).1 = v := by_contra fun n => w ⟨_,hx.2.1,n⟩
    exact w ⟨_,hx.2.2,fun n => r (b.trans n.symm)⟩
  rw [a,ncard_empty]
  exact (ncard_pos (by toFinite_tac)).mpr u
