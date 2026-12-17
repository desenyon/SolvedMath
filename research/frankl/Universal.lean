import Mix
/-! A common distribution on coordinates for all increasing weights,
or equivalently for all upper ideals of a single union-closed family. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X]
    {r : X → Finset V}

theorem mass_tests (r : X → Finset V) : ConeOfTests (Mass r) (score r) := by
  intro u v hu hv a b ha hb
  refine ⟨fun i => a*u i + b*v i,⟨fun i => add_nonneg
    (mul_nonneg ha.le (hu.pos i)) (mul_nonneg hb.le (hv.pos i)),?_⟩,?_⟩
  · intro i j e
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.inc e) ha.le)
      (mul_le_mul_of_nonneg_left (hv.inc e) hb.le)
  intro y
  simp only [score,add_mul,sum_add_distrib,mul_assoc,← mul_sum]

structure Law (r : X → Finset V) (p : V → ℝ) : Prop where
  pos : ∀ y, 0 ≤ p y
  norm : (∑ y ∈ ground r, p y) = 1

def Universal : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V), Table r →
    ∃ p : V → ℝ, Law r p ∧ ∀ w, Mass r w → 0 ≤ ∑ y ∈ ground r, p y * score r w y

theorem universal_of_real (h : RealVersion) : Universal := by
  intro V X _ _ r t
  have ne : ∃ w, Mass r w := ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  obtain ⟨p,j,d,g⟩ := (mass_tests r).distribution (ground r) ne (fun w => h V X r w t)
  exact ⟨p,⟨j,d⟩,g⟩

theorem Law.pick {p : V → ℝ} (l : Law r p) (f : V → ℝ)
    (e : 0 ≤ ∑ y ∈ ground r, p y * f y) (t : Table r) :
    ∃ y ∈ ground r, 0 ≤ f y := by
  obtain ⟨y,hy,top⟩ := exists_max_image _ f t.has_ground
  refine ⟨y,hy,e.trans ?_⟩
  calc
    _ ≤ ∑ z ∈ ground r, p z * f y :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (top z hz) (l.pos _)
    _ = _ := by rw [← sum_mul,l.norm,one_mul]

theorem real_of_universal (h : Universal) : RealVersion := by
  intro V X _ _ r w t m
  obtain ⟨_,l,g⟩ := h V X r t
  exact l.pick _ (g w m) t

theorem universal_iff : Conjecture ↔ Universal :=
  real_iff.trans ⟨universal_of_real,real_of_universal⟩

def UpperRows (r : X → Finset V) (s : Finset X) : Prop :=
  ∀ ⦃i j⦄, i ∈ s → r i ⊆ r j → j ∈ s

def idealsScore (r : X → Finset V) (s : Finset X) (y : V) : ℝ :=
  ∑ a ∈ s, (sign y (r a):ℝ)

def Simultaneous : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V), Table r →
    ∃ p : V → ℝ, Law r p ∧ ∀ s, UpperRows r s →
      0 ≤ ∑ y ∈ ground r, p y * idealsScore r s y

theorem upper_of_universal (h : Universal) : Simultaneous := by
  classical
  intro V X _ _ r t
  obtain ⟨p,l,g⟩ := h V X r t
  refine ⟨p,l,fun s u => ?_⟩
  let w (i) : ℝ := if i ∈ s then 1 else 0
  have m : Mass r w := by
    constructor
    · intro i
      unfold w
      split <;> simp
    intro i j ij
    by_cases e : i ∈ s
    · simp [w,e,u e ij]
    simp [w,e]
    split <;> simp
  have b (y) : score r w y = idealsScore r s y := by
    simp [score,w,ite_mul,idealsScore]
  simpa only [b] using g w m

theorem conjecture_of_upper (h : Simultaneous) : Conjecture := by
  intro V _ F hc ha
  have t := original_table hc ha
  obtain ⟨_,l,g⟩ := h V _ _ t
  obtain ⟨y,_,b⟩ := l.pick _ (g univ (fun _ _ _ _ => mem_univ _)) t
  have j : 0 ≤ ∑ a : ↥F, sign y a.val := by
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    simpa only [idealsScore,Int.cast_sum] using b
  rw [sum_coe_sort F (sign y),sum_sign] at j
  obtain ⟨S,hS,_⟩ := ha
  have := card_pos.mpr (show F.Nonempty from ⟨S,hS⟩)
  exact ⟨y,by omega,by omega⟩

theorem simultaneous_iff : Conjecture ↔ Simultaneous :=
  ⟨fun h => upper_of_universal (universal_iff.mp h),conjecture_of_upper⟩

end
end Frankl
