module
public import N.Pair

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

theorem occ_sub {W : Set V} : occ G D W ⊆ D := fun _ h => h.1

theorem occ_in {W : Set V} {e : E} (h : In G e W) :
    occ G (insert e D) W = insert e (occ G D W) := by
  ext a
  simp only [occ,mem_ofPred_eq,mem_insert_iff]
  grind

theorem occ_out {W : Set V} {e : E} (h : ¬In G e W) :
    occ G (insert e D) W = occ G D W := by
  ext a
  simp only [occ,mem_ofPred_eq,mem_insert_iff]
  grind

theorem occ_occ {U W : Set V} : occ G (occ G D W) U = occ G D (U ∩ W) := by
  ext e
  simp only [occ,mem_ofPred_eq,In,mem_inter_iff]
  tauto

variable [Finite E] [Finite V] {k : ℕ} {U W : Set V}

omit [Finite V] in
theorem blocked (h : Sparse G k D) (p : ¬ Sparse G k (insert a D)) :
    ∃ W, In G a W ∧ Tight G k D W := by
  have t : a ∉ D := fun e => p (by rwa [insert_eq_of_mem e])
  unfold Sparse at p
  push Not at p
  obtain ⟨W,u,z⟩ := p
  have m := h W u
  by_cases j : In G a W
  · rw [occ_in j,ncard_insert_of_notMem (fun b => t b.1)] at z
    exact ⟨W,j,by unfold Tight; omega⟩
  rw [occ_out j] at z
  exact (m.not_gt z).elim

omit [Finite V] in
theorem forbid (h : Tight G k D W) (p : In G a W) (e : a ∉ D) :
    ¬Sparse G k (insert a D) := by
  intro t
  have w := t W (inside p)
  rw [occ_in p,ncard_insert_of_notMem (fun b => e b.1)] at w
  unfold Tight at h
  omega

omit [Finite V] in
theorem tight_of_sub (h : Sparse G k X) (p : D ⊆ X) (e : Tight G k D W)
    (u : W.Nonempty) : occ G X W = occ G D W := by
  have z : occ G D W ⊆ occ G X W := fun _ k => ⟨p k.1,k.2⟩
  by_contra t
  have g := ncard_lt_ncard (show occ G D W ⊂ occ G X W from
    ⟨z,fun i => t (Subset.antisymm i z)⟩)
  have a := h W u
  unfold Tight at e
  omega

theorem release (h : Forest G D) (b : ¬Forest G (insert a D)) :
    ∃ W, In G a W ∧ Tight G 1 D W ∧
      ∀ e ∈ occ G D W, Forest G (insert a (D \ {e})) := by
  let S := {W | In G a W ∧ Tight G 1 D W}
  obtain ⟨W,⟨p,q⟩,m⟩ := (toFinite S).exists_minimal (blocked h b)
  refine ⟨W,p,q,?_⟩
  intro e he
  by_contra z
  obtain ⟨U,u,r⟩ := blocked (sparse_sub h sdiff_subset) z
  have g := tight_of_sub h sdiff_subset r (inside u)
  have t : Tight G 1 D U := by unfold Tight; rw [g]; exact r
  have s := both p u
  have l := m (show W ∩ U ∈ S from ⟨s,(combine h q t (inside s)).2⟩) inter_subset_left
  have i : In G e U := grow he.2 ((show W ⊆ W ∩ U from l).trans inter_subset_right)
  have o : e ∈ occ G D U := ⟨he.1,i⟩
  rw [g] at o
  exact o.1.2 rfl
