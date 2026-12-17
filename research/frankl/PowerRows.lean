import EdgeMass

/-! Inject a word and a starting row into a starting word and
a single row. The distinguished slot holds the starting row. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] {r : X → Finset V} {s : Finset X}
    {d : ℕ} {y : V}

abbrev words (s : Finset X) (d : ℕ) := Fin d → ↥s
abbrev cubeRow (r : X → Finset V) (s : Finset X) (d : ℕ) (u : words s d) :=
  stack (fun i : ↥s => r i.val) u

theorem cube_inj (inj : Function.Injective r) (s : Finset X) (d : ℕ) :
    Function.Injective (cubeRow r s d) := by
  intro u v h
  funext i
  apply Subtype.ext
  apply inj
  ext y
  have k : (i,y) ∈ cubeRow r s d u ↔ (i,y) ∈ cubeRow r s d v := by rw [h]
  simpa only [cubeRow,mem_stack] using k

theorem word_start (u : words s d) (i : Fin d) {a : X} (h : a ∈ starts r s y) :
    Function.update u i (⟨a,(start_iff.mp h).1⟩ : ↥s) ∈ starts (cubeRow r s d) univ (i,y) := by
  obtain ⟨_,n,b,hb,g⟩ := start_iff.mp h
  refine start_iff.mpr ⟨mem_univ _,by simpa only [cubeRow,mem_stack,Function.update_self] using n,
    Function.update u i ⟨b,hb⟩,mem_univ _,?_⟩
  ext ⟨j,z⟩
  by_cases e : j = i
  · subst j
    simp [cubeRow,g]
  simp [cubeRow,e,Function.update_of_ne]

theorem many_starts (r : X → Finset V) (s : Finset X) (i : Fin d) (y : V) :
    s.card^d * (starts r s y).card ≤ (starts (cubeRow r s d) univ (i,y)).card * s.card := by
  let f (p : words s d × ↥(starts r s y)) :
      ↥(starts (cubeRow r s d) univ (i,y)) × ↥s := (⟨_,word_start p.1 i p.2.property⟩,p.1 i)
  let g (p : ↥(starts (cubeRow r s d) univ (i,y)) × ↥s) :=
    (Function.update p.1.val i p.2, (p.1.val i).val)
  have e (p : words s d × ↥(starts r s y)) : g (f p) = (p.1,p.2.val) := by
    simp only [g,f,Function.update_idem,Function.update_self,Function.update_eq_self]
  have a : Function.Injective f := by
    intro u v h
    have l := congrArg g h
    rw [e,e,Prod.mk.injEq] at l
    exact Prod.ext l.1 (Subtype.ext l.2)
  simpa only [Fintype.card_prod,words,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    using Fintype.card_le_of_injective f a

theorem many_edges (r : X → Finset V) (s : Finset X) (d : ℕ) (D : Finset V) :
    d * (s.card^d * edges r s D) ≤
      edges (cubeRow r s d) univ (univ ×ˢ D) * s.card := by
  rw [edges,edges,sum_product,sum_mul]
  calc
    _ = ∑ _i : Fin d, (s.card^d * ∑ y ∈ D, (starts r s y).card) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [mul_sum,sum_mul]
      exact sum_le_sum fun y _ => many_starts r s i y
end
end Frankl.Cube
