module
public import N.Core

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

variable [Finite E] [Finite V]

theorem glue (h : Forest G X) (e : Tight G 1 X W)
    (u : Forest G (occ G Y W)) (v : ∀ a ∈ Y, ¬In G a W → a ∈ X) :
    Forest G Y := by
  intro U t
  rw [one_mul]
  by_cases r : (U ∩ W).Nonempty
  · have j := forest u r
    have p := forest h (show (U ∪ W).Nonempty from t.mono subset_union_left)
    rw [occ_occ,show U ∩ W ∩ W = U ∩ W by grind] at j
    let R := occ G Y U \ occ G Y (U ∩ W)
    have m : R ∪ occ G X W ⊆ occ G X (U ∪ W) := by
      rintro a (b|b)
      · exact ⟨v a b.1.1 (fun i => b.2 ⟨b.1.1,both b.1.2 i⟩),grow b.1.2 subset_union_left⟩
      exact ⟨b.1,grow b.2 subset_union_right⟩
    have d : Disjoint R (occ G X W) := disjoint_left.mpr fun _ b n =>
      b.2 ⟨b.1.1,both b.1.2 n.2⟩
    have z := ncard_le_ncard m
    rw [join d] at z
    have q : R.ncard + (occ G Y (U ∩ W)).ncard = (occ G Y U).ncard := by
      unfold R
      rw [ncard_sdiff_add_ncard,union_eq_self_of_subset_right]
      exact fun _ a => ⟨a.1,grow a.2 inter_subset_left⟩
    have a := ncard_union_add_ncard_inter U W
    simp only [Tight,one_mul] at e
    omega
  have b : occ G Y U ⊆ occ G X U :=
    fun a j => ⟨v a j.1 (fun c => r (inside (both j.2 c))),j.2⟩
  exact (Nat.add_le_add_right (ncard_le_ncard b) _).trans (forest h t)

theorem changed (h : Tight G 1 X W) (p : Forest G (occ G Y W))
    (q : ∀ e, ¬In G e W → (e ∈ Y ↔ e ∈ X))
    (d : a ∉ X) (g : Forest G (insert a X)) : a ∉ Y ∧ Forest G (insert a Y) := by
  have n : ¬In G a W := fun k => forbid h k d g
  refine ⟨fun b => d ((q _ n).mp b),glue (W := W) g ?_ ?_ ?_⟩
  · unfold Tight; rw [occ_out n]; exact h
  · rwa [occ_out n]
  intro j y t
  exact y.imp_right (q _ t).mp

theorem changed_step (h : Tight G 1 X W) (p : Forest G (occ G Y W))
    (q : ∀ e, ¬In G e W → (e ∈ Y ↔ e ∈ X))
    (d : a ∉ X) (f : b ∈ X) (z : ¬In G b W) (g : Forest G (insert a (X \ {b}))) :
    a ∉ Y ∧ b ∈ Y ∧ Forest G (insert a (Y \ {b})) := by
  have aux (D : Set E) : occ G (D \ {b}) W = occ G D W := by
    ext e
    simp only [occ,mem_ofPred_eq,mem_sdiff,mem_singleton_iff]
    grind
  have l : Tight G 1 (X \ {b}) W := by unfold Tight; rw [aux]; exact h
  have y : Forest G (occ G (Y \ {b}) W) := by rwa [aux]
  have v (e) (k : ¬In G e W) : e ∈ Y \ {b} ↔ e ∈ X \ {b} := by
    simp only [mem_sdiff,q e k]
  have r := changed l y v (fun t => d t.1) g
  exact ⟨fun t => r.1 ⟨t,fun u => d ((show a = b from u).symm ▸ f)⟩,(q b z).mpr f,r.2⟩
