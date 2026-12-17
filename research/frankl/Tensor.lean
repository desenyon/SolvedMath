import Round
/-! Take the coordinatewise product of indexed rows. -/
open Finset
namespace Frankl
variable {X V I : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    {r : X → Finset V} {w : X → ℕ}

def stack (r : X → Finset V) (u : I → X) : Finset (I × V) :=
  univ.biUnion fun i => (r (u i)).image (fun y => (i,y))

@[simp] theorem mem_stack {u : I → X} {i : I} {y : V} :
    (i,y) ∈ stack r u ↔ y ∈ r (u i) := by
  simp [stack]

theorem Table.stack_rows (t : Table r) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Table (stack (I := I) r) := by
  constructor
  · intro u v e
    funext i
    apply t.inj
    ext y
    rw [← mem_stack,← mem_stack,e]
  · intro u v
    let b i := (t.join (u i) (v i)).choose
    have d i : r (b i) = r (u i) ∪ r (v i) := (t.join (u i) (v i)).choose_spec
    refine ⟨b,?_⟩
    ext ⟨i,y⟩
    simp [d]
  · obtain ⟨a,y,h⟩ := t.live
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨fun _ => a,(i,y),mem_stack.mpr h⟩

def volume (w : X → ℕ) (u : I → X) : ℕ := ∏ i, w (u i)

theorem Rising.stack_rows (m : Rising r w) (I : Type) [Fintype I] [DecidableEq I] :
    Rising (stack (I := I) r) (volume w) := by
  intro u v e
  exact prod_le_prod fun i _ => m fun y h => mem_stack.mp (e (mem_stack.mpr h))

omit [DecidableEq I] in
theorem swap_volume (e : I ≃ I) (u : I → X) (w : X → ℕ) :
    volume w (u ∘ e) = volume w u := Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem all_copies [Fintype X] [Nonempty I] (hf : Conjecture) (t : Table r)
    (m : Rising r w) : ∃ y, ∀ i : I, 0 ≤
      ∑ u : I → X, down (volume w u) * sign y (r (u i)) := by
  obtain ⟨⟨j,y⟩,h⟩ := rounded hf (t.stack_rows I) (m.stack_rows I)
  refine ⟨y,fun i => ?_⟩
  have e (u : I → X) : sign (j,y) (stack r u) = sign y (r (u j)) := by simp [sign]
  simp only [e] at h
  apply h.trans_eq
  let f := (Equiv.swap j i).arrowCongr (Equiv.refl X)
  apply Fintype.sum_equiv f
  intro u
  change down (volume w u) * sign y (r (u j)) =
    down (volume w (u ∘ (Equiv.swap j i).symm)) * sign y (r (u ((Equiv.swap j i).symm i)))
  rw [swap_volume,Equiv.symm_swap,Equiv.swap_apply_right]

end Frankl
