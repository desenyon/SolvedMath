module
public import Coherent

@[expose] public section
namespace Independent
open Set
variable {E V : Type}

def Forest (G : E → V × V) (D : Set E) :=
  ∀ F ⊆ D, F.Nonempty → ∃ v : V, ∃ e ∈ F,
    (G e).1 ≠ (G e).2 ∧ ((G e).1 = v ∨ (G e).2 = v) ∧
    ∀ a ∈ F, (G a).1 = v ∨ (G a).2 = v → a = e

variable [Finite E] [Finite V] {G : E → V × V} {D : Set E}

theorem density : Forest G D ↔ Coherent.Forest G D := by
  constructor
  · intro h U z
    rw [one_mul]
    suffices t : ∀ n, ∀ U : Set V, U.ncard < n → U.Nonempty →
        (Coherent.occ G D U).ncard + 1 ≤ U.ncard from t _ U (Nat.lt_succ_self _) z
    intro n
    induction n with
    | zero => intro U k; omega
    | succ n ih =>
      intro W k w
      by_cases b : (Coherent.occ G D W).Nonempty
      · obtain ⟨v,e,p,d,q,m⟩ := h _ Coherent.occ_sub b
        have r : v ∈ W := q.elim (fun t => t ▸ p.2.1) (fun t => t ▸ p.2.2)
        have t : (W \ {v}).Nonempty := by
          rcases q with rfl|rfl
          · exact ⟨_,p.2.2,d.symm⟩
          exact ⟨_,p.2.1,d⟩
        have j := ncard_sdiff_singleton_add_one r
        have a := ih (W \ {v}) (by omega) t
        have s : Coherent.occ G D W \ {e} ⊆ Coherent.occ G D (W \ {v}) :=
          fun x u => ⟨u.1.1,⟨u.1.2.1,fun z => u.2 (m _ u.1 (Or.inl z))⟩,
            ⟨u.1.2.2,fun z => u.2 (m _ u.1 (Or.inr z))⟩⟩
        have o := ncard_le_ncard s
        have g := ncard_sdiff_singleton_add_one p
        omega
      rw [not_nonempty_iff_eq_empty.mp b,ncard_empty]
      exact (ncard_pos (by toFinite_tac)).mpr w
  intro h F p e
  let U := {v | (Coherent.star G v F).Nonempty}
  have t : U.Nonempty := by
    obtain ⟨a,k⟩ := e
    exact ⟨_,a,k,Or.inl rfl⟩
  have j : F ⊆ Coherent.occ G D U :=
    fun a b => ⟨p b,⟨a,b,Or.inl rfl⟩,⟨a,b,Or.inr rfl⟩⟩
  have o := ncard_le_ncard j
  have s := Coherent.forest h t
  obtain ⟨v,⟨a,k⟩,q⟩ := Coherent.degree G F 2 (fun _ b => Coherent.distinct h (p b))
    (show 2*F.ncard < 2*U.ncard by omega)
  refine ⟨v,a,k.1,Coherent.distinct h (p k.1),k.2,fun x b c => ?_⟩
  exact (ncard_le_one (s := Coherent.star G v F) (by toFinite_tac)).mp (by omega) x ⟨b,c⟩ _ k

theorem singleton (G : E → V × V) (x y : E) (k : ℕ)
    (hx : ∃ f : E → Fin k, ∀ i, Forest G {e | e ≠ x ∧ f e = i})
    (hy : ∃ g : E → Fin k, ∀ i, Forest G {e | e ≠ y ∧ g e = i}) :
    ∃ h : E → Fin k, ∀ i, Forest G {e | e ≠ x ∧ h e = i} ∧
      Forest G {e | e ≠ y ∧ h e = i} := by
  obtain ⟨f,u⟩ := hx
  by_cases l : x = y
  · subst y
    exact ⟨f,fun i => ⟨u i,u i⟩⟩
  obtain ⟨g,v⟩ := hy
  let P := {e | e ≠ x ∧ e ≠ y}
  have z : x ∉ P := fun t => t.1 rfl
  have w : y ∉ P := fun t => t.2 rfl
  have a : ∀ (h : E → Fin k) i, Coherent.part (insert x P) h i = {e | e ≠ y ∧ h e = i} := by
    intro h i; ext; simp only [Coherent.part,P,mem_insert_iff,mem_ofPred_eq]; grind
  have b : ∀ (h : E → Fin k) i, Coherent.part (insert y P) h i = {e | e ≠ x ∧ h e = i} := by
    intro h i; ext; simp only [Coherent.part,P,mem_insert_iff,mem_ofPred_eq]; grind
  have s : Coherent.Colors G (insert x P) g := fun i => by rw [a]; exact density.mp (v i)
  have r : Coherent.Colors G (insert y P) f := fun i => by rw [b]; exact density.mp (u i)
  obtain ⟨h,t,m⟩ := Coherent.coherent z w s r
  exact ⟨h,fun i => ⟨density.mpr (by rw [←b]; exact m i),density.mpr (by rw [←a]; exact t i)⟩⟩
