import TwoSteps

/-! Count the L-weight missed by members of U with multiplicity.
A source sending to a non-sink is missed at least twice. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y i : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

def misses (r : V → V → Prop) (D : Finset V) (i : V) :=
  D.filter fun v => ¬r v i

theorem missed_sum (p : V → ℤ) (r : V → V → Prop) (x : V) (D : Finset V) :
    (∑ v ∈ D, weight p (absent r x v)) =
      ∑ i ∈ incoming r x, ((misses r D i).card : ℤ) * p i := by
  have e (v) : absent r x v = (incoming r x).filter fun i => ¬r v i := by ext; simp
  simp only [e,weight,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← nsmul_eq_mul,← sum_const]
  unfold misses
  rw [sum_filter]

theorem missed_one (h : i ∈ uncovered r x D) : 1 ≤ (misses r D i).card := by
  obtain ⟨v,hv,_,vi⟩ := mem_uncovered.mp h
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,vi⟩⟩

theorem missed_twice (k : Packed r) (e : i ∈ crossInto r x (firstNeighbors r y))
    (n : i ∉ uncovered r x (sinks r y)) : 2 ≤ (misses r (firstNeighbors r y) i).card := by
  obtain ⟨hi,u,hu,iu⟩ := mem_filter.mp e
  have ui := k.oriented.asymmetric iu
  have ns : u ∉ sinks r y :=
    fun m => n (mem_uncovered.mpr ⟨u,m,mem_incoming.mp hi,ui⟩)
  have ex : ∃ v, r y v ∧ r u v := by
    by_contra hn
    exact ns (mem_sinks.mpr ⟨mem_firstNeighbors.mp hu,hn⟩)
  obtain ⟨v,yv,uv⟩ := ex
  have mu : u ∈ misses r (firstNeighbors r y) i := mem_filter.mpr ⟨hu,ui⟩
  have mv : v ∈ misses r (firstNeighbors r y) i :=
    mem_filter.mpr ⟨mem_firstNeighbors.mpr yv,fun vi => k.free ⟨i,u,v,iu,uv,vi⟩⟩
  by_contra! low
  exact different k.oriented uv (card_le_one.mp (by omega :
    (misses r (firstNeighbors r y) i).card ≤ 1) u mu v mv)

theorem missed_twice_sum (k : Packed r) (hp : ∀ i, 0 ≤ p i) (x y : V) :
    weight p (uncovered r x (firstNeighbors r y)) + weight p (crossInto r x (firstNeighbors r y)) ≤
      (∑ v ∈ firstNeighbors r y, weight p (absent r x v)) + weight p (uncovered r x (sinks r y)) := by
  let U := firstNeighbors r y
  let G := uncovered r x U
  let F := crossInto r x U
  let B := uncovered r x (sinks r y)
  let L := incoming r x
  have sub (S) : uncovered r x S ⊆ L := by
    intro i hi
    obtain ⟨_,_,e,_⟩ := mem_uncovered.mp hi
    exact mem_incoming.mpr e
  have fg : F ⊆ G := by
    intro i hi
    obtain ⟨a,u,b,c⟩ := mem_filter.mp hi
    exact mem_uncovered.mpr ⟨u,b,mem_incoming.mp a,k.oriented.asymmetric c⟩
  have calcSum (A : Finset V) (le : A ⊆ L) :
      weight p A = ∑ i ∈ L, if i ∈ A then p i else 0 := by
    have eq : L.filter (· ∈ A) = A := by
      ext i
      simp only [mem_filter,and_iff_right_iff_imp]
      exact fun hi => le hi
    rw [← sum_filter,eq]
    rfl
  rw [missed_sum,calcSum G (sub _),calcSum F (fg.trans (sub _)),calcSum B (sub _)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have pi := hp i
  have nn : 0 ≤ ((misses r U i).card : ℤ) * p i := mul_nonneg (by positivity) pi
  by_cases g : i ∈ G
  · have low := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ (misses r U i).card by exact_mod_cast missed_one g) pi
    by_cases f : i ∈ F
    · by_cases b : i ∈ B
      · simp only [ite_eq_left g,ite_eq_left f,ite_eq_left b]
        rw [one_mul] at low
        exact add_le_add_left low _
      have high := mul_le_mul_of_nonneg_right
        (show (2:ℤ) ≤ (misses r U i).card by exact_mod_cast missed_twice k f b) pi
      simp only [ite_eq_left g,ite_eq_left f,ite_eq_right b,add_zero]
      rwa [two_mul] at high
    rw [one_mul] at low
    simp only [ite_eq_left g,ite_eq_right f,add_zero]
    exact low.trans (le_add_of_nonneg_right (by split <;> omega))
  have f : i ∉ F := fun e => g (fg e)
  simp only [ite_eq_right g,ite_eq_right f,add_zero]
  exact add_nonneg nn (by split <;> omega)

end
end Triangle.Strict
