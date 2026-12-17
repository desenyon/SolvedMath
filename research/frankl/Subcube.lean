import Sparse

/-! Keep any selection of rows and directions. Increasing weights
give the ordinary edge count on each upper layer of the selection. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] {r : X → Finset V}
    {s H : Finset X} {D : Finset V} {w : X → ℝ} {d k : ℕ}

def inside (r : X → Finset V) (w : X → ℝ) (s : Finset X) (D : Finset V) :=
  ∑ x ∈ D, ∑ i ∈ starts r s x, w i

theorem restricted (s : Finset X) (u : UpperRows r H) (x : V) :
    (starts r s x).filter (fun i => i ∈ H) = starts r (s ∩ H) x := by
  ext i
  rw [mem_filter,start_iff,start_iff,mem_inter]
  constructor
  · rintro ⟨⟨a,h,j,hj,e⟩,k⟩
    exact ⟨⟨a,k⟩,h,j,mem_inter.mpr ⟨hj,u k (by rw [e];exact subset_insert _ _)⟩,e⟩
  rintro ⟨⟨a,k⟩,h,j,hj,e⟩
  exact ⟨⟨a,h,j,(mem_inter.mp hj).1,e⟩,k⟩

theorem inside_mark (s : Finset X) (u : UpperRows r H) (D : Finset V) :
    inside r (mark H) s D = (edges r (s ∩ H) D : ℝ) := by
  simp only [inside,mark,sum_boole,restricted s u,edges,Nat.cast_sum]

theorem sum_mark (s H : Finset X) : ∑ i ∈ s, mark H i = ((s ∩ H).card:ℝ) := by
  have e : s.filter (fun i => i ∈ H) = s ∩ H := by ext i;simp
  simp only [mark,sum_boole,e]

variable [Fintype X]

theorem inside_rate (inj : Function.Injective r) (m : Mass r w) (D : Finset V)
    (h : s.card^d ≤ 2^k) :
    2 * (d:ℝ) * inside r w s D ≤ (k:ℝ) * ∑ i ∈ s, w i := by
  refine by_layers (fun u => 2 * (d:ℝ) * inside r u s D ≤ (k:ℝ) * ∑ i ∈ s, u i) ?_ ?_ w m
  · intro H u
    rw [inside_mark _ u,sum_mark]
    exact_mod_cast rate inj D ((Nat.pow_le_pow_left
      (card_le_card (show s ∩ H ⊆ s from inter_subset_left)) d).trans h)
  intro u v a _ _ ha p q
  have l : inside r (layer u v a) s D = inside r u s D + a * inside r v s D := by
    simp only [inside,layer,sum_add_distrib,mul_sum]
  rw [l]
  have j : ∑ i ∈ s, layer u v a i = (∑ i ∈ s, u i) + a * ∑ i ∈ s, v i := by
    simp only [layer,sum_add_distrib,mul_sum]
  rw [j]
  linarith only [p,mul_le_mul_of_nonneg_left q ha]
end
end Frankl.Cube
