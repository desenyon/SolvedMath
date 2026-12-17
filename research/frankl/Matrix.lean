import FixedShare

/-! A law on pairs gives a law on each side. For an additive payoff
only the two marginal laws are needed. -/
open Finset
namespace Frankl.Joint
noncomputable section
variable {V X Y : Type} [DecidableEq V] [Fintype X] [Fintype Y]
    {r : X → Finset V} {s : Y → Finset V}

def left (_r : X → Finset V) (s : Y → Finset V) (m : V × V → ℝ) (a : V) :=
  ∑ b ∈ ground s, m (a,b)

def right (r : X → Finset V) (_s : Y → Finset V) (m : V × V → ℝ) (b : V) :=
  ∑ a ∈ ground r, m (a,b)

def both (g h : V → ℝ) (z : V × V) := g z.1 + h z.2

theorem margins (r : X → Finset V) (s : Y → Finset V) (m : V × V → ℝ) (g h : V → ℝ) :
    mean (ground r ×ˢ ground s) m (both g h) =
      mean (ground r) (left r s m) g + mean (ground s) (right r s m) h := by
  simp only [mean,left,right,both,sum_product,mul_add,sum_add_distrib,sum_mul]
  rw [sum_comm (s := ground s) (t := ground r) (f := fun b a => m (a,b)*h b)]

theorem laws {m : V × V → ℝ} (a : ∀ z, 0 ≤ m z) (n : ∑ z ∈ ground r ×ˢ ground s, m z = 1) :
    Law r (left r s m) ∧ Law s (right r s m) := by
  rw [sum_product] at n
  refine ⟨⟨fun _ => sum_nonneg fun _ _ => a _,n⟩,
    ⟨fun _ => sum_nonneg fun _ _ => a _,?_⟩⟩
  unfold right
  rwa [sum_comm]

theorem plus (r : X → Finset V) (p g h : V → ℝ) :
    mean (ground r) p (fun a => g a + h a) = mean (ground r) p g + mean (ground r) p h := by
  simp only [mean,mul_add,sum_add_distrib]

theorem law_max {p : V → ℝ} (l : Law r p) (g : V → ℝ) (t : Table r) :
    ∃ i ∈ ground r, mean (ground r) p g ≤ g i := by
  obtain ⟨i,hi,u⟩ := exists_max_image (ground r) g t.has_ground
  have e := sum_le_sum (s := ground r) (fun j hj => mul_le_mul_of_nonneg_left (u j hj) (l.pos j))
  rw [← sum_mul,l.norm,one_mul] at e
  exact ⟨i,hi,e⟩
end
end Frankl.Joint
