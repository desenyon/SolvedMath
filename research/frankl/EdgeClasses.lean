import Subcube

/-! Any label constant on the chosen internal edges splits the
estimate into independent parts. In particular we can fix all
coordinates outside the chosen block. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X Y : Type} [DecidableEq V] [DecidableEq Y]
    {r : X → Finset V} {s : Finset X} {D : Finset V} {w : X → ℝ} {d k : ℕ}

def Stable (r : X → Finset V) (s : Finset X) (D : Finset V) (f : X → Y) : Prop :=
  ∀ x ∈ D, ∀ i ∈ s, ∀ j ∈ s, r j = insert x (r i) → f i = f j

omit [DecidableEq Y] in
theorem outside (r : X → Finset V) (s : Finset X) (D : Finset V) :
    Stable r s D (fun i => r i \ D) := by
  intro x hx i _ j _ e
  ext y
  by_cases a : y = x
  · simp [a,hx]
  simp [e,a]

theorem class_starts {f : X → Y} (a : Stable r s D f) {x : V} (hx : x ∈ D)
    (u : Y) : (starts r s x).filter (fun i => f i = u) =
      starts r (s.filter (fun i => f i = u)) x := by
  ext i
  rw [mem_filter,start_iff,start_iff,mem_filter]
  constructor
  · rintro ⟨⟨hi,n,j,hj,e⟩,g⟩
    exact ⟨⟨hi,g⟩,n,j,mem_filter.mpr ⟨hj,(a x hx i hi j hj e).symm.trans g⟩,e⟩
  rintro ⟨⟨hi,g⟩,n,j,hj,e⟩
  exact ⟨⟨hi,n,j,(mem_filter.mp hj).1,e⟩,g⟩

theorem partition {f : X → Y} (a : Stable r s D f) (w : X → ℝ) :
    inside r w s D =
    ∑ u ∈ s.image f, inside r w (s.filter (fun i => f i = u)) D := by
  unfold inside
  rw [sum_comm (s := s.image f)]
  apply sum_congr rfl
  intro x hx
  have h : ∀ i ∈ starts r s x, f i ∈ s.image f :=
    fun i hi => mem_image_of_mem _ (start_iff.mp hi).1
  rw [← sum_fiberwise_of_maps_to h w]
  apply sum_congr rfl
  intro u _
  rw [class_starts a hx]

variable [Fintype X]

theorem classes_rate (inj : Function.Injective r) (m : Mass r w)
    {f : X → Y} (a : Stable r s D f)
    (h : ∀ u ∈ s.image f, (s.filter (fun i => f i = u)).card^d ≤ 2^k) :
    2 * (d:ℝ) * inside r w s D ≤ (k:ℝ) * ∑ i ∈ s, w i := by
  have l : ∀ i ∈ s, f i ∈ s.image f := fun _ hi => mem_image_of_mem _ hi
  rw [partition a,← sum_fiberwise_of_maps_to l w,mul_sum,mul_sum]
  exact sum_le_sum fun u hu => inside_rate inj m D (h u hu)
end
end Frankl.Cube
