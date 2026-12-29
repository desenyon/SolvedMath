module
public import E.Correlate

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] {n m k : ℕ}

theorem pivot_index (odd : (2:F) ≠ 0) {A : Arr F n m} (h : ¬Bad A) (e : m+(k+1)=n) :
    ∃ (S : Finset (Fin n)) (p : (Row n (m+1) → F) → Fin n), S.card = k+1 ∧
      ∀ i ∈ S, ∀ a b, feat A b = feat A a + feat A i →
        p (feat A a) = i ∨ p (feat A b) = i := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,g⟩ := h
  let S := univ \ univ.image r
  have a : S.card = k+1 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hr,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  have avoid (i) (hi : i ∈ S) (l) : i ≠ r l := fun w =>
    (mem_sdiff.mp hi).2 (mem_image.mpr ⟨l,mem_univ _,w.symm⟩)
  let z (i) (hi : i ∈ S) : Row n (m+1) := ⟨add i r,add_inj hr (avoid i hi)⟩
  let P (f : Row n (m+1) → F) (i : Fin n) := ∃ hi : i ∈ S, f (z i hi) ≠ 0
  let p (f) := if q : ∃ j, P f j then q.choose else (⟨0,by omega⟩ : Fin n)
  have sel (f) (i) (hi : P f i) : P f (p f) := by
    unfold p
    rw [dite_eq_left (show ∃ j, P f j from ⟨_,hi⟩)]
    exact Exists.choose_spec _
  refine ⟨S,p,a,?_⟩
  intro i hi u v he
  have uniq (j) (hj : j ∈ S) (ne : j ≠ i) :
      feat A u (z j hj) = 0 ∧ feat A v (z j hj) = 0 := by
    have miss (l) : i ≠ add j r l := by
      cases l using Fin.cases
      · exact ne.symm
      exact avoid i hi _
    let T : Row n (m+2) := ⟨add i (add j r),add_inj (add_inj hr (avoid j hj)) miss⟩
    have t := null_sum odd A T he
    rw [block_comm] at t
    change minor (add (basisAt i) (add (basisAt u) A)) (add i (add j r)) = 0 at t
    rw [basis_head _ miss] at t
    have w : feat A i (z j hj) = 0 := basis_miss A miss
    rw [he,Pi.add_apply,w,_root_.add_zero]
    exact ⟨t,t⟩
  by_cases q : feat A u (z i hi) = 0
  · right
    have w : feat A i (z i hi) = minor A r := basis_head A (avoid i hi)
    obtain ⟨hj,hv⟩ := sel (feat A v) i ⟨hi, by rw [he,Pi.add_apply,q,zero_add,w];exact g⟩
    exact Classical.byContradiction fun ne => hv (uniq _ hj ne).2
  left
  obtain ⟨hj,hu⟩ := sel (feat A u) i ⟨hi,q⟩
  exact Classical.byContradiction fun ne => hu (uniq _ hj ne).1
