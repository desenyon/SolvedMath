import PowerRows

/-! Tensor amplification removes rounding losses in the exponent.
All rates are certified by integer inequalities. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] {r : X → Finset V} {s : Finset X}
    {d k : ℕ}

theorem rate (inj : Function.Injective r) (D : Finset V) (h : s.card^d ≤ 2^k) :
    2 * d * edges r s D ≤ k * s.card := by
  by_cases ne : s.Nonempty
  · have p := pow_pos (card_pos.mpr ne) d
    have cap : (univ : Finset (words s d)).card ≤ 2^k := by simpa [words] using h
    have c := count (cube_inj inj s d) (univ ×ˢ D) _ k cap
    simp only [card_univ,words,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at c
    apply Nat.le_of_mul_le_mul_right _ p
    calc
      _ = 2 * (d * (s.card^d * edges r s D)) := by ring
      _ ≤ 2 * (edges (cubeRow r s d) univ (univ ×ˢ D) * s.card) :=
        Nat.mul_le_mul_left _ (many_edges _ _ _ _)
      _ = 2 * edges (cubeRow r s d) univ (univ ×ˢ D) * s.card := by ring
      _ ≤ (k * s.card^d) * s.card := Nat.mul_le_mul_right _ c
      _ = _ := by ring
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [edges,starts]

def alive (r : X → Finset V) (s : Finset X) := s.filter fun a => r a ≠ ∅

variable [Fintype X] {w : X → ℝ}

theorem trim (b : Failure r w) (s : Finset X) (x : V) :
    starts r s x = starts r (alive r s) x := by
  ext i
  rw [start_iff,start_iff]
  constructor
  · rintro ⟨a,n,j,g,z⟩
    have e : x ∈ r j := by rw [z];simp
    have l : r i ≠ ∅ := by
      intro q
      exact b.no_single (row_sub r j e) ⟨j,by rw [z,q];rfl⟩
    exact ⟨mem_filter.mpr ⟨a,l⟩,n,j,mem_filter.mpr ⟨g,ne_empty_of_mem e⟩,z⟩
  rintro ⟨a,n,j,g,z⟩
  exact ⟨(mem_filter.mp a).1,n,j,(mem_filter.mp g).1,z⟩

def N (r : X → Finset V) := (alive r univ).card

theorem upper_rate (b : Failure r w) (h : (N r)^d ≤ 2^k) (s : Finset X) :
    2 * d * edges r s (ground r) ≤ k * s.card := by
  have l : (alive r s).card ≤ N r :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩)
  have e : edges r s (ground r) = edges r (alive r s) (ground r) :=
    sum_congr rfl fun x _ => congrArg card (trim b s x)
  rw [e]
  exact (rate b.table.inj _ ((Nat.pow_le_pow_left l d).trans h)).trans
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

theorem weighted_rate (b : Failure r w) (h : (N r)^d ≤ 2^k) {u : X → ℝ} (m : Mass r u) :
    2 * (d:ℝ) * total r u ≤ (k:ℝ) * size u := by
  refine by_layers (fun v => 2 * (d:ℝ) * total r v ≤ (k:ℝ) * size v) ?_ ?_ u m
  · intro s hs
    rw [total_mark b.table hs,mark_size]
    exact_mod_cast upper_rate b h s
  intro v z a mv mz ha e f
  rw [total_layer b.table mv mz ha,layer_size]
  linarith only [e,mul_le_mul_of_nonneg_left f ha]
end
end Frankl.Cube
