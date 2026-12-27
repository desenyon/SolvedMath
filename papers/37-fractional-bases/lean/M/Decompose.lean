module
public import M.Change

@[expose] public section
noncomputable section
namespace Bases
open Modulus Finset Equiv Sum
variable {D I J K : Type} [Fintype D] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {V : I → D → ℂ} {b : I → Bool} {s : Finset I} {p : ℕ}

def Prior (D : Type) [Fintype D] (p n : ℕ) :=
  ∀ (T : Type) [Fintype T] [DecidableEq T], Fintype.card T < n →
    ∀ (U : T → D → ℂ), (∀ i, normalized (U i)) → ∀ a, Solved p U a

def splitAtSet (s : Finset I) (f : K ≃ ↥s) :
    K ⊕ {i // i ∉ s} ≃ I :=
  (sumCongr f (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ s))

omit [DecidableEq I] [DecidableEq J] [Fintype D] [Fintype K] [DecidableEq K] in
theorem card_parts (e : K ⊕ J ≃ I) [Fintype K] :
    Fintype.card K + Fintype.card J = Fintype.card I := by
  simpa only [Fintype.card_sum] using Fintype.card_congr e

variable [Nonempty D]
omit [Nonempty D] in
theorem solve_packet (hV : ∀ i, normalized (V i))
    (h : Packet V b s) (ih : Prior D p (Fintype.card I)) (f : K ≃ ↥s)
    (stepH : ∀ (U : K → D → ℂ) (W : {i // i ∉ s} → D → ℂ) (a : {i // i ∉ s} → Bool),
      (∀ k, normalized (U k)) → (∀ j, normalized (W j)) →
      (∀ i j, weak false (a j) (overlap (U i) (W j))) →
      (∀ i, (∑ j, overlap (U i) (W j)^4) ≤ cutoff) →
      (∃ i, ∀ k, 99/100 ≤ overlap (U k) (U i)) →
      Prior D p (Fintype.card K + Fintype.card {i // i ∉ s}) →
      Solved p (Sum.elim U W) (Sum.elim (fun _ => false) a)) :
    Solved p V b := by
  let e := splitAtSet s f
  let U := fun k => V (f k)
  let W := fun j : {i // i ∉ s} => V j
  let a := fun j : {i // i ∉ s} => b j
  have he : V ∘ e = Sum.elim U W := by funext x; cases x <;> rfl
  have hb : b ∘ e = Sum.elim (fun _ => false) a := by
    ext x
    rcases x with k|j
    · exact h.ordinary _ (f k).property
    rfl
  apply relabel_solved p V b e
  rw [he,hb]
  refine stepH U W a (fun _ => hV _) (fun _ => hV _) ?_ ?_ ?_ ?_
  · intro i j
    have hs := h.isolated _ (f i).property _ j.property
    rwa [h.ordinary _ (f i).property] at hs
  · intro i
    have hl := h.light _ (f i).property
    have hc := load_congr e V (inl i)
    rw [he,splitLoad] at hc
    change load U i + _ = load V (f i) at hc
    linarith [load_nn U i]
  · obtain ⟨i,hi,ha⟩ := h.center
    obtain ⟨k,hk⟩ := f.surjective ⟨i,hi⟩
    refine ⟨k,fun j => ?_⟩
    unfold U
    rw [hk]
    exact ha _ (f j).property
  · rwa [card_parts e]

theorem solve_many (hp : Good p) (hV : ∀ i, normalized (V i)) (h : Packet V b s)
    (ih : Prior D p (Fintype.card I)) (hn : 3 ≤ s.card) : Solved p V b := by
  have hcard : 3 ≤ Fintype.card ↥s := by simpa using hn
  apply solve_packet hV h ih (Equiv.refl _)
  intro U W a hu hw hs hl hz hrec
  exact remove hp hu hw hcard hs hl hz (hrec _ (by omega) W hw a)

theorem solve_two (hp : Good p) (hV : ∀ i, normalized (V i)) (h : Packet V b s)
    (ih : Prior D p (Fintype.card I)) (hn : s.card = 2) : Solved p V b := by
  let f : Bool ≃ ↥s := Fintype.equivOfCardEq (by simp [hn])
  apply solve_packet hV h ih f
  intro U W a hu hw hs hl hz hrec
  have he : two (U false) (U true) = U := by funext k;cases k <;> rfl
  have lo : 99/100 ≤ overlap (U false) (U true) := by
    obtain ⟨i,hz⟩ := hz
    cases i
    · rw [rev];exact hz true
    exact hz false
  have hr : Solved p (Sum.elim (two (U false) (U true)) W) (Sum.elim plain a) := by
    refine replace_pair hp (hu false) (hu true) hw lo (by rwa [he]) (by rwa [he]) ?_
    intro z hz
    apply hrec _ (by simp) _ _ _
    rintro (i|j)
    · exact hz
    exact hw j
  rw [he] at hr
  exact hr

end Bases
