module
public import N.Count
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

def hit (G : Ends E V) (v : V) (e : E) := (G e).1 = v ∨ (G e).2 = v
def star (G : Ends E V) (v : V) (D : Set E) := {e ∈ D | hit G v e}
def tip (G : Ends E V) (v : V) (e : E) := if (G e).1 = v then (G e).2 else (G e).1

theorem ends (p : hit G v a) (U : Set V) :
    In G a U ↔ v ∈ U ∧ tip G v a ∈ U := by
  unfold In tip
  unfold hit at p
  split <;> grind

variable [Finite E] [Finite V]

omit [Finite V] in
theorem away (l : Sparse G 2 D) (h : a ∈ D) :
    tip G v a ≠ v := by
  have r := distinct l h
  unfold tip
  split <;> grind

omit [Finite E] [Finite V] in
theorem sumCount [Fintype E] (D : Set E) : ∑ e, (if e ∈ D then 1 else 0 : ℕ) = D.ncard := by
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem degree (G : Ends E V) (D : Set E) (n : ℕ)
    (q : ∀ e ∈ D, (G e).1 ≠ (G e).2)
    (p : 2 * D.ncard < n * {v | (star G v D).Nonempty}.ncard) :
    ∃ v, (star G v D).Nonempty ∧ (star G v D).ncard < n := by
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite V
  let U := {v | (star G v D).Nonempty}
  have deg : ∑ v, (star G v D).ncard = 2*D.ncard := by
    simp_rw [←sumCount]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases b : e ∈ D
    · have d : (G e).1 ≠ (G e).2 := q e b
      have f (v) : (if e ∈ star G v D then 1 else 0 : ℕ) =
          (if (G e).1 = v then 1 else 0) + if (G e).2 = v then 1 else 0 := by
        simp only [star,mem_ofPred_eq,b,true_and,hit]
        split_ifs <;> grind
      simp_rw [f]
      rw [Finset.sum_add_distrib]
      simp [b]
    simp only [star,mem_ofPred_eq,b,false_and,ite_false,Finset.sum_const_zero,mul_zero]
  by_contra! bad
  have g : n * U.ncard ≤ ∑ v, (star G v D).ncard := by
    rw [←sumCount,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    split
    · next p => specialize bad v p; simpa using bad
    simp
  exact p.not_ge (g.trans_eq deg)

theorem small (h : Near X Y) (l : Sparse G 2 X) (r : Sparse G 2 Y)
    (z : (X ∪ Y).Nonempty) : ∃ v, (star G v (X ∪ Y)).Nonempty ∧
    (star G v (X ∪ Y)).ncard ≤ 3 := by
  let U := {v | (star G v (X ∪ Y)).Nonempty}
  have t : U.Nonempty := by
    obtain ⟨e,b⟩ := z
    exact ⟨(G e).1,e,b,Or.inl rfl⟩
  have a := l U t
  rw [show occ G X U = X by
    apply Subset.antisymm (fun _ b => b.1)
    exact fun e b => ⟨b,⟨e,Or.inl b,Or.inl rfl⟩,⟨e,Or.inl b,Or.inr rfl⟩⟩] at a
  have q : (Y \ X).ncard ≤ 1 := (ncard_le_one (by toFinite_tac)).mpr (fun _ u _ w => h.2 u w)
  have i := ncard_sdiff_add_ncard Y X
  rw [union_comm] at i
  obtain ⟨v,e,m⟩ := degree G (X ∪ Y) 4 (fun _ b => b.elim (distinct l) (distinct r))
    (show 2*(X ∪ Y).ncard < 4*U.ncard by omega)
  exact ⟨v,e,by omega⟩
