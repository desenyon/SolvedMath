import Slope

/-! Fourier–Motzkin elimination on attainable integer tests. Start from
strictly positive unit weights. In the lifting step scale the previous
weights by a positive integer and add nonnegative mass at one row. -/
open Finset
namespace Triangle.ArcDual
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}

omit [Fintype V] in
def dot (T : Finset V) (q f : V → ℤ) := ∑ v ∈ T, q v * f v

def cancelAt (x : V) (f g : V → ℤ) (v : V) := f x * g v + (-g x) * f v

omit [Fintype V] in
theorem restore (x : V) (hx : x ∈ T) (F : Finset (V → ℤ))
    (q : V → ℤ) (hq : ∀ v ∈ T, 0 < q v)
    (keep : ∀ f ∈ F, 0 ≤ f x → dot T q f ≤ 0)
    (pair : ∀ f ∈ F, 0 < f x → ∀ g ∈ F, g x < 0 → dot T q (cancelAt x f g) ≤ 0) :
    ∃ p : V → ℤ, (∀ v ∈ T, 0 < p v) ∧ ∀ f ∈ F, dot T p f ≤ 0 := by
  classical
  let B := F.filter fun g => 0 < dot T q g
  have neg (g) (hg : g ∈ B) : g x < 0 := by
    obtain ⟨h,k⟩ := mem_filter.mp hg
    exact lt_of_not_ge fun a => k.not_ge (keep g h a)
  by_cases n : B.Nonempty
  · obtain ⟨g,hg,m⟩ := max_ratio B (dot T q) (fun f => -f x) n
      (fun i hi => neg_pos.mpr (neg i hi))
    have gn := neg g hg
    obtain ⟨gm,gp⟩ := mem_filter.mp hg
    let p := fun i => (-g x) * q i + if i = x then dot T q g else 0
    refine ⟨p,?_,?_⟩
    · intro i hi
      have h := mul_pos (neg_pos.mpr gn) (hq i hi)
      unfold p
      split <;> omega
    intro f hf
    have e : dot T p f = -g x * dot T q f + dot T q g * f x := by
      unfold p dot
      simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,mul_assoc,sum_ite_eq',hx,ite_true,
        ← mul_sum]
    rw [e]
    by_cases h : 0 < f x
    · have z := pair f hf h g gm gn
      have u : dot T q (cancelAt x f g) = -g x * dot T q f + dot T q g * f x := by
        unfold dot cancelAt
        rw [mul_sum,sum_mul,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      exact u ▸ z
    by_cases b : 0 < dot T q f
    · have t := m f (mem_filter.mpr ⟨hf,b⟩)
      rw [neg_mul (f x),mul_comm (f x)] at t
      omega
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr gn).le (le_of_not_gt b))
      (mul_nonpos_of_nonneg_of_nonpos gp.le (le_of_not_gt h))
  exact ⟨q,hq,fun f hf => le_of_not_gt fun h => n ⟨f,mem_filter.mpr ⟨hf,h⟩⟩⟩

end
end Triangle.ArcDual
