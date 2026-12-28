module
public import N.Safe

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

def cut (G : Ends E V) (v : V) (a b : E) (D : Set E) :=
  {e ∈ D | ¬hit G v e ∨ (e = a ∧ b ∈ D)}

def link (G : Ends E V) (v : V) (a b : E) : Ends E V :=
  fun e => if e = a then (tip G v a, tip G v b) else G e

theorem cutDiff (h : (X \ Y).Subsingleton) (pb : hit G v b) :
    (cut G v a b X \ cut G v a b Y).Subsingleton := by
  intro u hu w hw
  have x : ∀ i ∈ X, i ∉ Y → ∀ j ∈ X, j ∉ Y → i = j :=
    fun _ i m _ j n => h ⟨i,m⟩ ⟨j,n⟩
  simp only [cut,mem_ofPred_eq,mem_sdiff] at hu hw
  grind

theorem outside (p : ¬hit G v c) (pa : hit G v a) (U : Set V) :
    In (link G v a b) c U ↔ In G c (U \ {v}) := by
  have h : c ≠ a := by grind
  simp only [In,link,ite_eq_right h,mem_sdiff,mem_singleton_iff]
  unfold hit at p
  tauto

variable [Finite E] [Finite V]

theorem safe (l : Sparse G 2 D) (pa : hit G v a) (s : ¬Danger G v D a b) :
    Sparse (link G v a b) 2 (cut G v a b D) := by
  intro U hu
  let W := U \ {v}
  let R := occ (link G v a b) (cut G v a b D) U
  have others (e : E) (g : e ∈ R) (h : e ≠ a) : e ∈ occ G D W := by
    have n := g.1.2.resolve_right (fun t => h t.1)
    exact ⟨g.1.1,(outside n pa U).mp g.2⟩
  have w : W.ncard ≤ U.ncard := ncard_le_ncard sdiff_subset
  change R.ncard + 2 ≤ 2*U.ncard
  by_cases ha : a ∈ R
  · have i := ha.1.1
    have j := (ha.1.2.resolve_left (not_not.mpr pa)).2
    have g : tip G v a ∈ U ∧ tip G v b ∈ U := by simpa [In,link] using ha.2
    have p : tip G v a ∈ W := ⟨g.1,away l i⟩
    have q : tip G v b ∈ W := ⟨g.2,away l j⟩
    have h := l W ⟨_,p⟩
    have d : (occ G D W).ncard + 2 ≠ 2*W.ncard :=
      fun e => s ⟨i,j,W,fun t => t.2 rfl,p,q,e⟩
    have z := ncard_le_ncard (show R ⊆ insert a (occ G D W) from
      fun e g => or_iff_not_imp_left.mpr (others e g))
    have y : a ∉ occ G D W := fun t => ((ends pa _).mp t.2).1.2 rfl
    rw [ncard_insert_of_notMem y] at z
    omega
  have z := ncard_le_ncard (show R ⊆ occ G D U from fun e h => by
    have t := others e h (by grind)
    exact ⟨t.1,grow t.2 sdiff_subset⟩)
  exact (Nat.add_le_add_right z _).trans (l U hu)
