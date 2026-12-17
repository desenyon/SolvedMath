import Least

/-! Integer coordinate responses without using an inverse over a field.
An underdetermined homogeneous system has a nonzero integer solution.
Apply this to every system with a single row omitted. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

theorem vanish (r : V → V → Prop) (S U : Finset V) (lt : S.card < U.card) :
    ∃ w : V → ℤ, (∃ x ∈ U, w x ≠ 0) ∧ (∀ x, x ∉ U → w x = 0) ∧
      ∀ i ∈ S, evalRow r w i = 0 := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by simpa using lt)
    refine ⟨atom x 1,⟨x,hx,by simp [atom]⟩,?_,by simp⟩
    intro i hi
    exact ite_eq_right (fun he : x = i => hi (he ▸ hx))
  | @insert v S hv ih =>
    rw [card_insert_of_notMem hv] at lt
    obtain ⟨w,⟨x,hx,wx⟩,off,eq⟩ := ih U (by omega)
    by_cases ew : evalRow r w v = 0
    · exact ⟨w,⟨x,hx,wx⟩,off,fun i hi => (mem_insert.mp hi).elim
        (fun e => e.symm ▸ ew) (eq i)⟩
    have := card_erase_add_one hx
    obtain ⟨u,⟨y,hy,uy⟩,off',eq'⟩ := ih (U.erase x) (by omega)
    have offu (i) (hi : i ∉ U) := off' i (fun h => hi (mem_erase.mp h).2)
    by_cases eu : evalRow r u v = 0
    · exact ⟨u,⟨y,(mem_erase.mp hy).2,uy⟩,offu,fun i hi => (mem_insert.mp hi).elim
        (fun e => e.symm ▸ eu) (eq' i)⟩
    let a := evalRow r u v
    let b := -evalRow r w v
    refine ⟨fun t => a*w t + b*u t,⟨x,hx,?_⟩,?_,?_⟩
    · dsimp only
      rw [off' x (notMem_erase x U),mul_zero,add_zero]
      exact mul_ne_zero eu wx
    · intro i hi
      dsimp only
      rw [off i hi,offu i hi,mul_zero,mul_zero,add_zero]
    intro i hi
    rw [combine]
    rcases mem_insert.mp hi with rfl|h
    · unfold a b;ring
    rw [eq i h,eq' i h,mul_zero,mul_zero,add_zero]

def Response (r : V → V → Prop) (i : V) (w : V → ℤ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ 0 < evalRow r w i ∧ ∀ x, x ≠ i → evalRow r w x = 0

theorem neg_eval (r : V → V → Prop) (w : V → ℤ) (x : V) :
    evalRow r (fun i => -w i) x = -evalRow r w x := by simp [evalRow,sum_neg_distrib]

theorem Reflects.response (h : Reflects r) (i : V) : ∃ w, Response r i w := by
  classical
  obtain ⟨w,⟨x,_,ne⟩,_,hz⟩ := vanish r (univ.erase i) univ
    (card_erase_lt_of_mem (mem_univ i))
  have e (u) (hu : u ≠ i) := hz u (mem_erase.mpr ⟨hu,mem_univ u⟩)
  have lift (z : V → ℤ) (a : 0 < evalRow r z i)
      (b : ∀ u, u ≠ i → evalRow r z u = 0) : Response r i z := by
    refine ⟨h _ ?_,a,b⟩
    intro u
    by_cases k : u = i
    · exact k.symm ▸ a.le
    exact (b u k).ge
  rcases lt_trichotomy (evalRow r w i) 0 with lo|eq|hi
  · exact ⟨_,lift (fun v => -w v) (by rw [neg_eval];omega)
      (fun u hu => by rw [neg_eval,e u hu,neg_zero])⟩
  · have z (v) : evalRow r w v = 0 := by
      by_cases k : v = i
      · exact k.symm ▸ eq
      exact e v k
    have a := h w (fun v => (z v).ge) x
    have b := h (fun v => -w v) (fun v => by rw [neg_eval,z,neg_zero]) x
    omega
  exact ⟨w,lift w hi e⟩

theorem Reflects.reverse (h : Reflects r) : Reflects (rev r) := by
  classical
  intro p hp x
  obtain ⟨w,hw,hx,hz⟩ := h.response x
  have k := sum_nonneg (s := univ) (fun y _ => mul_nonneg (hw y) (hp y))
  rw [← duality r w p,sum_eq_single x] at k
  · exact nonneg_of_mul_nonneg_left k hx
  · exact fun y _ ne => by rw [hz y ne,mul_zero]
  simp

end
end Triangle.Strict
