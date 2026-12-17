import Response

/-! Choose equal-gain weights on both orientations. They need not
coincide. Scaling gives the same gain and total on both sides. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}

theorem Reflects.lower (h : Reflects r) (w : V → ℤ) (a : ℤ) (ha : 0 ≤ a)
    (hm : ∀ i, a ≤ evalRow r w i) (x : V) : a ≤ 3*w x := by
  have t : ∀ i, 0 ≤ evalRow r (fun j => 3*w j + (-a)*atom x 1 j) i := by
    intro i
    rw [combine,test]
    have e : coeff r i x ≤ 3 := by
      unfold coeff mark
      split <;> split <;> decide
    have := mul_le_mul_of_nonneg_left e ha
    have := hm i
    rw [neg_mul]
    omega
  have k := h _ t x
  simp [atom] at k
  omega

theorem Reflects.level (h : Reflects r) :
    ∃ (w : V → ℤ) (a : ℤ), 0 < a ∧ (∀ x, 0 < w x) ∧ ∀ x, evalRow r w x = a := by
  classical
  have fill (S : Finset V) : ∃ (w : V → ℤ) (a : ℤ), 0 < a ∧
      ∀ x, evalRow r w x = if x ∈ S then a else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,1,Int.zero_lt_one,by simp [evalRow]⟩
    | @insert x S hx ih =>
      obtain ⟨w,a,ha,he⟩ := ih
      obtain ⟨p,_,hp,hz⟩ := h.response x
      let b := evalRow r p x
      refine ⟨fun v => b*w v+a*p v,b*a,mul_pos hp ha,?_⟩
      intro v
      rw [combine,he]
      by_cases e : v = x
      · subst v
        simp [hx,b,mul_comm]
      simp only [hz v e,mul_zero,add_zero,mem_insert,e,false_or]
      split <;> simp
  obtain ⟨w,a,ha,he⟩ := fill univ
  simp only [mem_univ,ite_true] at he
  exact ⟨w,a,ha,fun v => by have := h.lower w a ha.le (fun u => (he u).ge) v;omega,he⟩

theorem Reflects.feasible (h : Reflects r) : Feasible r := by
  obtain ⟨w,a,ha,hp,he⟩ := h.level
  exact ⟨w,hp,fun v => by rw [he];exact ha⟩

structure Levels (r : V → V → Prop) (p q : V → ℤ) (a : ℤ) : Prop where
  pos : 0 < a
  left : ∀ x, 0 < p x
  right : ∀ x, 0 < q x
  out : ∀ x, evalRow r p x = a
  incoming : ∀ x, evalRow (rev r) q x = a
  same : ∑ v, p v = ∑ v, q v

theorem scale (r : V → V → Prop) (w : V → ℤ) (b : ℤ) (x : V) :
    evalRow r (fun v => b*w v) x = b*evalRow r w x := by
  unfold evalRow
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Reflects.levels (h : Reflects r) : ∃ p q a, Levels r p q a := by
  obtain ⟨w,a,ha,hp,he⟩ := h.level
  obtain ⟨u,b,hb,hq,hu⟩ := h.reverse.level
  refine ⟨fun i => b*w i,fun i => a*u i,b*a,mul_pos hb ha,fun i => mul_pos hb (hp i),
    fun i => mul_pos ha (hq i),fun i => by rw [scale,he],fun i => by rw [scale,hu,mul_comm],?_⟩
  have e := duality r w u
  simp only [he,hu,← sum_mul] at e
  rw [← mul_sum,← mul_sum,mul_comm b,mul_comm a]
  exact e.symm

end
end Triangle.Strict
