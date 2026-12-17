import FourAside

/-! At order eight the absence of a single-successor pair in either
direction forces minimum indegree and outdegree two. A vertex with
three outgoing arcs splits the other seven vertices into 3,2,2. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V}

def Branches (r : V → V → Prop) : Prop := ∀ v u, ∃ t, r v t ∧ t ≠ u

theorem Packed.branches (k : Packed r) (small : Fintype.card V ≤ 9) : Branches r := by
  intro v u
  by_contra! hn
  obtain ⟨t,ht⟩ := card_pos.mp (k.good.out v)
  have vt := mem_firstNeighbors.mp ht
  have s : Single r v u := by
    intro i
    exact ⟨hn i,fun e => by rw [e,← hn t vt];exact vt⟩
  have := s.ten k
  omega

theorem Packed.two_out (k : Packed r) (small : Fintype.card V ≤ 9) (v : V) :
    2 ≤ (firstNeighbors r v).card := by
  classical
  obtain ⟨t,ht⟩ := card_pos.mp (k.good.out v)
  obtain ⟨s,vs,ne⟩ := k.branches small v t
  by_contra! hn
  exact ne (card_le_one.mp (by omega : (firstNeighbors r v).card ≤ 1) s
    (mem_firstNeighbors.mpr vs) t ht)

theorem Packed.three_out [Nonempty V] (k : Packed r) (n : Fintype.card V = 8) :
    ∃ v, (firstNeighbors r v).card = 3 := by
  classical
  by_contra! hn
  have b (v) : evalRow r (fun _ => -1) v ≥ 0 := by
    have part := Triangle.partition k.oriented v
    have := k.two_neutrals v
    have m : 2 ≤ (incoming r v).card := k.reverse.two_out (by omega) v
    have := hn v
    rw [formula]
    simp only [sum_const,nsmul_eq_mul,mul_neg_one,card_univ]
    omega
  obtain ⟨v⟩ := ‹Nonempty V›
  have := k.reflects _ b v
  omega

structure Frame (r : V → V → Prop) (x : V) : Prop extends Packed r where
  branch : Branches r
  three : (firstNeighbors r x).card = 3
  twoN : (neutral r x).card = 2
  twoI : (incoming r x).card = 2

theorem Packed.frame [Nonempty V] (k : Packed r) (n : Fintype.card V = 8) :
    ∃ x, Frame r x := by
  obtain ⟨x,hx⟩ := k.three_out n
  have p := Triangle.partition k.oriented x
  have := k.two_neutrals x
  have m : 2 ≤ (incoming r x).card := k.reverse.two_out (by omega) x
  exact ⟨x,k,k.branches (by omega),hx,by omega,by omega⟩

theorem Frame.sink (f : Frame r x) :
    ∃ c, r x c ∧ ∀ v, r x v → ¬r c v := by
  classical
  have ne : firstNeighbors r x ≠ univ :=
    fun e => f.oriented.loopless x (mem_firstNeighbors.mp (e.symm ▸ mem_univ x))
  obtain ⟨c,hc,b⟩ := f.proper (card_pos.mp (f.good.out x)) ne
    (w := fun _ => 1) (fun _ _ => Int.zero_lt_one)
  refine ⟨c,mem_firstNeighbors.mp hc,?_⟩
  simp only [coeff,mark,mul_one,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_ite_eq,hc,ite_true,← sum_filter,sum_const,nsmul_eq_mul,mul_one,f.three] at b
  intro v xv cv
  have m : 0 < ((firstNeighbors r x).filter (r c)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_firstNeighbors.mpr xv,cv⟩⟩
  change 3*(((firstNeighbors r x).filter (r c)).card : ℤ) + 1 - ↑(3:ℕ) ≤ 0 at b
  omega

end
end Triangle.Strict
