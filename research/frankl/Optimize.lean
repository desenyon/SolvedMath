import Targets

/-! Equivalence of fixed, adaptive and dual tests for each pivot. -/
open Finset
namespace Frankl.Joint
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x : V} {k : ℝ}

def FailureTest (r : X → Finset V) (x : V) (k : ℝ) (w : X → ℝ) : Prop :=
  ∃ u v, Mass (leftRows r x) u ∧ Mass (rightRows r x) v ∧
    ∀ i ∈ ground (leftRows r x), ∀ j ∈ ground (rightRows r x),
      first r x k w i + score (leftRows r x) u i +
        (second r k w j + score (rightRows r x) v j) < 0

theorem equivalent :
    Possible r x k ↔ Fixed (leftRows r x) (rightRows r x) (Mass r)
      (first r x k) (second r k) := by
  constructor
  · rintro ⟨p,q,c,l,h⟩
    exact ⟨p,q,c,l,fun w m => (meets_iff c.toLaw).mp (h w m)⟩
  rintro ⟨p,q,c,l,h⟩
  exact ⟨p,q,c,l,fun w m => (meets_iff c.toLaw).mpr (h w m)⟩

theorem possible_adaptive (t : Table r) (l : Table (leftRows r x)) (o : Table (rightRows r x))
    (k : ℝ) :
    Possible r x k ↔ ∀ w, Mass r w →
      ∃ p q, Common (leftRows r x) p ∧ Common (rightRows r x) q ∧ Meets r x k p q w := by
  rw [equivalent,(duality l o (target_cone t x k) (target_zero r x k)).1]
  constructor <;> intro h w m <;> obtain ⟨p,q,a,b,y⟩ := h w m
  · exact ⟨p,q,a,b,(meets_iff a.toLaw).mpr y⟩
  exact ⟨p,q,a,b,(meets_iff a.toLaw).mp y⟩

theorem possible_dual (t : Table r) (l : Table (leftRows r x)) (o : Table (rightRows r x))
    (k : ℝ) : ¬Possible r x k ↔ ∃ w, Mass r w ∧ FailureTest r x k w := by
  rw [equivalent,(duality l o (target_cone t x k) (target_zero r x k)).2,not_not]
  constructor
  · rintro ⟨w,u,v,c,h,d,e⟩
    exact ⟨w,c,u,v,h,d,e⟩
  rintro ⟨w,c,u,v,h,d,e⟩
  exact ⟨w,u,v,c,h,d,e⟩

theorem FailureTest.loss {w : X → ℝ} (f : FailureTest r x k w)
    {p q} (l : Table (leftRows r x)) (o : Table (rightRows r x))
    (a : Common (leftRows r x) p) (b : Common (rightRows r x) q) :
    ¬ Meets r x k p q w := by
  obtain ⟨u,v,hu,hv,no⟩ := f
  intro e
  have g : Adaptive (leftRows r x) (rightRows r x) (fun z => z = w)
      (first r x k) (second r k) := by
    rintro _ rfl
    exact ⟨_,_,a,b,(meets_iff a.toLaw).mp e⟩
  exact g.no_certificate l o ⟨w,u,v,rfl,hu,hv,no⟩

theorem FailureTest.projection {w : X → ℝ} (f : FailureTest r x k w)
    (m : Rows r w) (hk : 3 < k)
    {p q} (l : Table (leftRows r x)) (o : Table (rightRows r x))
    (a : Common (leftRows r x) p) (b : Common (rightRows r x) q) :
    2 * mean (kept r x) q (freq r w) < size w := by
  have d := f.loss l o a b
  unfold Meets rightRows at d
  rw [trace_ground (erase_subset _ _)] at d
  have g := m.two_laws o b a
  unfold blendValue at g
  unfold leftRows at d
  by_contra! e
  have y := mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr e)
  exact d (by linarith only [g,y])
end
end Frankl.Joint
