import Reduction

/-! A weighted directed version of the elementary maximum-degree
proof of Mantel's bound. An underlying edge is counted once. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p : V → ℤ}

def massOut (r : V → V → Prop) (p : V → ℤ) (v : V) :=
  ∑ u ∈ firstNeighbors r v, p u

def neighborhood (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact firstNeighbors r v ∪ firstNeighbors (rev r) v

@[simp] theorem mem_neighborhood {u v : V} :
    u ∈ neighborhood r v ↔ r v u ∨ r u v := by simp [neighborhood,rev]

theorem neighborhood_sum (hr : IsOriented r) (p : V → ℤ) (v : V) :
    ∑ u ∈ neighborhood r v, p u = massOut r p v + massOut (rev r) p v := by
  classical
  have d : Disjoint (firstNeighbors r v) (firstNeighbors (rev r) v) :=
    disjoint_left.mpr fun _ ha hb => hr.asymmetric (mem_firstNeighbors.mp ha)
      ((mem_firstNeighbors (r := rev r)).mp hb)
  exact sum_union d

theorem weighted_count (r : V → V → Prop) (p : V → ℤ) :
    ∑ v, p v * massOut r p v = ∑ v, p v * massOut (rev r) p v := by
  classical
  have eq (s : V → V → Prop) (v : V) : massOut s p v = ∑ u, mark s v u * p u := by
    simp only [mark,ite_mul,one_mul,zero_mul,← sum_filter]
    have e : univ.filter (s v) = firstNeighbors s v := by ext;simp
    rw [e];rfl
  simp only [eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change _ = p i * (mark r j i * p j)
  ring

theorem neighborhood_independent (ht : ¬HasTriangle r)
    (hn : ¬HasShortcut r univ) (x : V) : IndependentSet r (neighborhood r x) := by
  intro u hu v hv e
  rcases mem_neighborhood.mp hu with a|a <;> rcases mem_neighborhood.mp hv with b|b
  · exact hn ⟨x,mem_univ _,u,mem_univ _,v,mem_univ _,a,e,b⟩
  · exact ht ⟨x,u,v,a,e,b⟩
  · exact hn ⟨u,mem_univ _,x,mem_univ _,v,mem_univ _,a,b,e⟩
  exact hn ⟨u,mem_univ _,v,mem_univ _,x,mem_univ _,e,b,a⟩

theorem mantel [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : ¬HasShortcut r univ) (hp : ∀ v, 0 < p v) :
    4*(∑ v, p v * massOut r p v) ≤ (∑ v, p v)^2 := by
  classical
  let W := ∑ v, p v
  let d := fun v => ∑ u ∈ neighborhood r v, p u
  obtain ⟨x,_,mx⟩ := exists_max_image univ d univ_nonempty
  let S := neighborhood r x
  let M := d x
  have hs : ∑ v ∈ S, p v = M := rfl
  have rest : ∑ v ∈ univ \ S, p v = W - M := by
    rw [sum_sdiff_eq_sub (subset_univ _),hs]
  have k : IndependentSet r S := neighborhood_independent ht hn x
  have a (v) (hv : v ∈ S) : d v ≤ W-M := by
    rw [← rest]
    apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => (hp u).le)
    intro u hu
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_neighborhood.mp hu).elim
      (k v hv u h) (k u h v hv)⟩
  have b : (∑ v, p v * d v) ≤ (W-M)*M + M*(W-M) := by
    rw [← sum_sdiff (subset_univ S)]
    apply add_le_add
    · rw [← rest, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mx i (mem_univ i)) (hp i).le
    conv => rhs; lhs; rw [← hs]
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (a i hi) (hp i).le
  unfold d at b
  simp only [neighborhood_sum hr,mul_add,sum_add_distrib,← weighted_count r p] at b
  calc
    _ ≤ 2*((W-M)*M+M*(W-M)) := by omega
    _ = W^2 - (W-2*M)^2 := by ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

end
end Triangle.Strict
