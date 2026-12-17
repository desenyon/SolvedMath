import Separation

/-! A proper homogeneous set can be contracted. Choose one of its
vertices with nonpositive internal threshold score and move the
entire weight of the set there. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem Least.prime (k : Least r) : PrimeSet r univ := by
  classical
  intro D hs hd hm
  by_contra hn
  obtain ⟨p,hp,hg⟩ := k.good
  have nd := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨a,ha,ha'⟩ := k.proper nd (fun e => hn (by rw [e])) (w := p) (fun v _ => hp v)
  let E := univ \ D
  let U := insert a E
  let w := fun v => if v = a then ∑ u ∈ D, p u else p v
  have pos (v : V) : 0 < w v := by
    unfold w
    split
    · exact sum_pos (fun i _ => hp i) nd
    exact hp v
  have na : a ∉ E := by simp [E,ha]
  have ne : U ≠ univ := by
    have eq : U.card = (univ : Finset V).card - D.card + 1 := by
      unfold U E
      rw [card_insert_of_notMem na,card_sdiff_of_subset hs]
    have := card_le_card hs
    intro h
    rw [h] at eq
    omega
  obtain ⟨x,hx,hnp⟩ := k.proper (show U.Nonempty from ⟨a,mem_insert_self _ _⟩)
    ne (w := w) (fun v _ => pos v)
  have old := hg x
  unfold evalRow at old
  rw [← sum_sdiff hs] at old
  have same : (∑ v ∈ E, coeff r x v * w v) = ∑ v ∈ E, coeff r x v * p v :=
    sum_congr rfl fun v hv => by
      rw [show w v = p v from ite_eq_right (fun e : v = a => na (e ▸ hv))]
  unfold U at hnp hx
  rw [sum_insert na,same,show w a = ∑ u ∈ D, p u from ite_eq_left rfl] at hnp
  change 0 < (∑ v ∈ E, coeff r x v * p v) + _ at old
  rcases mem_insert.mp hx with h|h
  · subst x
    rw [diag k.oriented,zero_mul] at hnp
    omega
  have e : coeff r x a * (∑ u ∈ D, p u) = ∑ u ∈ D, coeff r x u * p u := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    have nn := (mem_sdiff.mp h).2
    rw [off (show x ≠ a from fun e => nn (e.symm ▸ ha)),
        off (show x ≠ v from fun e => nn (e.symm ▸ hv))]
    simp only [mark,(hm a ha v hv x (mem_univ x) nn).2]
  rw [e] at hnp
  omega

end
end Triangle.Strict
