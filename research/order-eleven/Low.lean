import Absorption
import Neutrals

/-! Simultaneously lower the weights of all targets that share
no predecessor with x, and compare with the neutral mass bound. -/

open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V}
  {p q : V → ℤ} {a : ℤ}

theorem Least.unshared_mass (k : Least r) (l : Levels r p q a)
    (D : Finset V) (nx : x ∉ D) (back : ∀ j ∈ D, ¬r j x)
    (no : ∀ i, r i x → ∀ j ∈ D, ¬r i j) :
    a ≤ p x ∨ a + weight p D ≤ 2*p x := by
  by_contra! bad
  have half := k.reflects.half k.oriented l x
  let d := weight p D
  have dp : 0 < d := by unfold d; omega
  let t := min (p x) d
  have tp : 0 < t := lt_min (l.left x) dp
  let w := fun i => if i ∈ D then p i else 0
  have sumw : ∑ i, w i = d := by simp [w,d,weight]
  let S := univ \ ({x} : Finset V)
  let f := fun j => d*p j + (-t)*w j
  have mem (i) : i ∈ S ↔ i ≠ x := by simp [S]
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := card_pos.mp (k.good.out x)
    exact ⟨j, (mem j).mpr (different k.oriented (mem_firstNeighbors.mp hj)).symm⟩
  have proper : S ≠ univ := fun e => ((mem x).mp (e.symm ▸ mem_univ x)) rfl
  have nn (i) : 0 ≤ f i := by
    by_cases hi : i ∈ D
    · simp only [f,w,ite_eq_left hi,neg_mul]
      have := mul_le_mul_of_nonneg_right (min_le_right (p x) d) (l.left i).le
      unfold t
      omega
    simpa [f,w,hi] using (mul_pos dp (l.left i)).le
  obtain ⟨i,hi,b⟩ := k.weak_proper hs proper nn
  have row := sum_sdiff (f := fun j => coeff r i j * f j) (subset_univ ({x} : Finset V))
  change (∑ j ∈ S, coeff r i j * f j) + _ = evalRow r f i at row
  have fx : f x = d*p x := by simp [f,w,nx]
  rw [sum_singleton,fx] at row
  have out : evalRow r f i = d*a + (-t)*evalRow r w i := by
    unfold f
    rw [combine,l.out]
  rw [out,off ((mem i).mp hi)] at row
  by_cases ix : r i x
  · have wi : w i = 0 := ite_eq_right (fun h => back i h ix)
    have zw : ∑ j ∈ firstNeighbors r i, w j = 0 :=
      sum_eq_zero (fun j hj => ite_eq_right (fun h => no i ix j h (mem_firstNeighbors.mp hj)))
    rw [marked.mpr ix,formula,wi,zw,sumw] at row
    have lt : 2*p x < a + t := by unfold t d; omega
    have h := mul_lt_mul_of_pos_left lt dp
    rw [mul_add,mul_left_comm d 2,mul_comm d t] at h
    norm_num at row
    omega
  rw [missed.mpr ix] at row
  have bound : evalRow r w i ≤ 2*d := by
    rw [←sumw,mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ?_
    · by_cases e : i = j
      · subst j; rw [diag k.oriented];decide
      rw [off e]
      have := (bounds r i j).2
      omega
    unfold w
    split <;> first | exact (l.left j).le | exact le_rfl
  have cost := mul_le_mul_of_nonneg_left bound tp.le
  have lt := mul_lt_mul_of_pos_left bad.1 dp
  have le := mul_le_mul_of_nonneg_left (min_le_left (p x) d) dp.le
  rw [mul_left_comm t 2,mul_comm t d] at cost
  unfold t at *
  norm_num at row
  omega


theorem Least.indegree_two_price (k : Least r) (l : Levels r p q a)
    (two : (firstNeighbors (rev r) x).card = 2) :
    a ≤ p x := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have pre (i) : r i x ↔ i = u ∨ i = v := by
    have e : i ∈ firstNeighbors (rev r) x ↔ r i x := mem_firstNeighbors
    rw [←e,eq,mem_insert,mem_singleton]
  let U := firstNeighbors r u ∪ firstNeighbors r v
  let B := univ \ ({u,v} : Finset V)
  let D := B \ U
  have mem (j) : j ∈ D ↔ ¬r j x ∧ ¬r u j ∧ ¬r v j := by
    simp [D,B,U,pre,mem_firstNeighbors]
  have nx : x ∉ D := fun e => ((mem x).mp e).2.1 ((pre u).mpr (.inl rfl))
  have back (j) (hj : j ∈ D) := ((mem j).mp hj).1
  have no (i) (ix : r i x) (j) (hj : j ∈ D) : ¬r i j := by
    rcases (pre i).mp ix with rfl|rfl
    · exact ((mem j).mp hj).2.1
    exact ((mem j).mp hj).2.2
  rcases k.unshared_mass l D nx back no with h|bad
  · exact h
  have sub : B \ D ⊆ U := by
    intro j hj
    exact Classical.byContradiction fun hn =>
      (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hn⟩)
  have lo := weight_mono (fun i => (l.left i).le) sub
  have loD : weight p (B \ D) + weight p D = weight p B := weight_diff p (sdiff_subset : D ⊆ B)
  have lo' := weight_diff p (subset_univ ({u,v} : Finset V))
  have hi : weight p (firstNeighbors r u ∪ firstNeighbors r v) +
      weight p (firstNeighbors r u ∩ firstNeighbors r v) =
      weight p (firstNeighbors r u) + weight p (firstNeighbors r v) := sum_union_inter
  have db : ({x} : Finset V) ⊆ firstNeighbors r u ∩ firstNeighbors r v :=
    singleton_subset_iff.mpr (mem_inter.mpr
      ⟨mem_firstNeighbors.mpr ((pre u).mpr (.inl rfl)),
       mem_firstNeighbors.mpr ((pre v).mpr (.inr rfl))⟩)
  have dup := weight_mono (fun i => (l.left i).le) db
  have t := triple_score k.oriented x p
  have z := l.neutral_mass k x
  have b := l.out x
  have c := l.out u
  have d := l.out v
  have f := k.reflects.half k.oriented l x
  have hp := l.pos
  rw [formula,formula,score,eq] at t
  rw [formula] at b c d
  unfold U B at lo
  unfold B at loD
  unfold weight at *
  simp only [sum_insert (show u ∉ ({v} : Finset V) by simpa using ne),sum_singleton] at lo' dup t
  have upper : 9*(p u+p v) ≤ 4*(∑ j, p j)-5*a-7*p x := by omega
  have lower : (∑ j, p j)+3*p x ≤ 2*(p u+p v)+2*a + 3*(∑ j ∈ D, p j) := by omega
  have total : 0 ≤ ∑ j, p j := sum_nonneg fun j _ => (l.left j).le
  omega

theorem Least.outdegree_two_price (k : Least r) (l : Levels r p q a)
    (two : (firstNeighbors r x).card = 2) :
    a ≤ q x :=
  k.reverse.indegree_two_price l.reverse two

def outsidePair (r : V → V → Prop) (x y : V) :=
  y ≠ x ∧ ¬r y x ∧ ∀ i, r i x → ¬r i y

theorem Least.unshared_drop (k : Least r) (l : Levels r p q a)
    (small : p x < a) (h : outsidePair r x y) :
    r x y ∧ a + p y ≤ 2*p x ∧ p y < p x := by
  have step {u v} (low : p u < a) (t : outsidePair r u v) : a + p v ≤ 2*p u := by
    have e := k.unshared_mass l (x := u) {v} (by simp [t.1.symm])
      (by simpa using t.2.1) (by simpa using t.2.2)
    simpa [weight] using e.resolve_left (not_le.mpr low)
  have le := step small h
  refine ⟨?_,le,by omega⟩
  by_contra n
  have := step (show p y < a by omega) (v := x)
    ⟨h.1.symm,n,fun i iy ix => h.2.2 i ix iy⟩
  omega

theorem Least.unshared_unique (k : Least r) (l : Levels r p q a)
    (small : p x < a) (h : outsidePair r x y) (g : outsidePair r x z) :
    y = z := by
  by_contra ne
  have e := k.unshared_mass l (x := x) {y,z} (by simp [h.1.symm,g.1.symm])
    (by simp [h.2.1,g.2.1])
    (by intro i hi; simp [h.2.2 i hi,g.2.2 i hi])
  simp [weight,ne] at e
  have s := k.reflects.half k.oriented l y
  have t := k.reflects.half k.oriented l z
  omega

end
end Triangle.Strict
#print axioms Triangle.Strict.Least.unshared_drop
#print axioms Triangle.Strict.Least.unshared_unique
#print axioms Triangle.Strict.Least.unshared_mass
#print axioms Triangle.Strict.Least.indegree_two_price
#print axioms Triangle.Strict.Least.outdegree_two_price
