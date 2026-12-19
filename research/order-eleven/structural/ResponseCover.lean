import Positive
import Absorption

/-!
Extend the replacement bound to nonnegative inputs with nonnegative
surpluses. Applying the resulting inequality to a single-row response
gives a lower bound on the level weight at a vertex whenever two other
targets jointly cover its predecessor set.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q w : V → ℤ} {a : ℤ} {B M : Finset V} {x y z : V}

theorem Least.biclique_positive (k : Least r) (hp : ∀ i, 0 < p i)
    (good : ∀ i, 0 < evalRow r p i) (many : 2 ≤ B.card)
    (edges : ∀ i ∈ B, ∀ j ∈ M, r i j) :
    weight p B + 3*weight p M ≤ ∑ i, p i := by
  let A := univ.filter fun i => ∃ j ∈ B, r i j
  let S := univ \ B
  have ne := card_pos.mp (show 0 < B.card by omega)
  have hc : 0 < weight p B := sum_pos (fun i _ => hp i) ne
  have m : M ⊆ S := fun i hi => mem_sdiff.mpr
    ⟨mem_univ _,fun ib => k.oriented.loopless i (edges i ib i hi)⟩
  have dis : Disjoint A M := by
    refine disjoint_left.mpr ?_
    intro i ia im
    obtain ⟨_,j,jb,ij⟩ := mem_filter.mp ia
    exact k.oriented.asymmetric ij (edges j jb i im)
  have cut (i) (im : i ∈ M) (j) (ja : j ∈ A) (ij : r i j) : False := by
    obtain ⟨_,u,ub,ju⟩ := mem_filter.mp ja
    exact k.free ⟨i,j,u,ij,ju,edges u ub i im⟩
  obtain ⟨v,hv⟩ := ne
  have nv : v ∉ S := fun e => (mem_sdiff.mp e).2 hv
  have proper : insert v S ≠ univ := by
    intro e
    have f := congrArg Finset.card e
    rw [card_insert_of_notMem nv] at f
    unfold S at f
    rw [card_sdiff_of_subset (subset_univ B)] at f
    have := card_le_card (subset_univ B)
    omega
  have total : weight p S + weight p B = ∑ i, p i := weight_diff p (subset_univ B)
  rcases k.one_vertex hp hc nv proper m dis cut with h|⟨i,_,bad⟩
  · omega
  have eat : weight p (portion r B i) ≤ (if i ∈ A then weight p B else 0) := by
    split
    · exact weight_mono (fun j => (hp j).le) (filter_subset _ _)
    next n =>
      have e : portion r B i = ∅ := eq_empty_of_forall_notMem fun j hj =>
        n (mem_filter.mpr ⟨mem_univ _,j,mem_portion.mp hj⟩)
      simp [e,weight]
  have d : Disjoint S B := disjoint_left.mpr fun _ h b => (mem_sdiff.mp h).2 b
  have both := split_neighbors d p p r i
  have eq : S ∪ B = univ := sdiff_union_of_subset (subset_univ _)
  have portionEq : portion r univ i = firstNeighbors r i := by ext; simp
  simp only [ite_self,eq,portionEq] at both
  change weight p (firstNeighbors r i) = weight p (portion r S i) + weight p (portion r B i) at both
  have pos := good i
  rw [formula] at pos
  unfold weight at *
  omega

theorem Least.biclique_nonnegative (k : Least r) (nn : ∀ i, 0 ≤ w i)
    (non : ∀ i, 0 ≤ evalRow r w i) (many : 2 ≤ B.card)
    (edges : ∀ i ∈ B, ∀ j ∈ M, r i j) :
    weight w B + 3*weight w M ≤ ∑ i, w i := by
  obtain ⟨p,hp,good⟩ := k.good
  let t := (∑ i, p i) + 1
  have tp : 0 < t := by
    have g : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (hp i).le
    unfold t
    omega
  let u := fun i => 1*p i + t*w i
  have hu (i) : 0 < u i := add_pos_of_pos_of_nonneg
    (mul_pos Int.zero_lt_one (hp i)) (mul_nonneg tp.le (nn i))
  have pos (i) : 0 < evalRow r u i := by
    unfold u
    rw [combine,one_mul]
    exact add_pos_of_pos_of_nonneg (good i) (mul_nonneg tp.le (non i))
  have b := k.biclique_positive hu pos many edges
  have pb : 0 ≤ weight p B := sum_nonneg fun i _ => (hp i).le
  have pm : 0 ≤ weight p M := sum_nonneg fun i _ => (hp i).le
  by_contra! bad
  have large := mul_le_mul_of_nonneg_left
    (show (∑ i, w i)+1 ≤ weight w B+3*weight w M by omega) tp.le
  rw [mul_add,mul_one,mul_add,mul_left_comm t 3] at large
  unfold weight at *
  simp only [u,one_mul,sum_add_distrib,←mul_sum] at b
  unfold t at *
  omega

theorem Least.response_inter (k : Least r) (h : Response r x w) (ne : x ≠ y) :
    3*weight w (firstNeighbors r x ∩ firstNeighbors r y) + w x < ∑ i, w i := by
  have non (i) : 0 ≤ evalRow r w i := by
    by_cases eq : i = x
    · subst i; exact h.2.1.le
    exact (h.2.2 i eq).ge
  have b := k.biclique_nonnegative h.1 non
    (show 2 ≤ ({x,y} : Finset V).card by simp [ne])
    (M := firstNeighbors r x ∩ firstNeighbors r y)
    (by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_firstNeighbors.mp (mem_inter.mp hj).1
      exact mem_firstNeighbors.mp (mem_inter.mp hj).2)
  have eq : weight w {x,y} = w x + w y := by simp [weight,ne]
  have := h.positive_off ne.symm
  omega

/-- If every predecessor of x sends to one of two other specified
vertices, then the level price at x exceeds the common surplus. -/
theorem Least.two_cover_price (k : Least r) (l : Levels r p q a)
    (xy : x ≠ y) (xz : x ≠ z) (cover : ∀ i, r i x → r i y ∨ r i z) :
    a < p x := by
  obtain ⟨w,h⟩ := k.reflects.reverse.response x
  let I := fun v => firstNeighbors (rev r) v
  let Y := I x ∩ I y
  let Z := I x ∩ I z
  have sub : I x ⊆ Y ∪ Z := by
    intro i hi
    have ix : rev r x i := mem_firstNeighbors.mp hi
    rcases cover i ix with e|e
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,mem_firstNeighbors.mpr (show rev r y i from e)⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,mem_firstNeighbors.mpr (show rev r z i from e)⟩)
  have b : weight w (I x) ≤ weight w Y + weight w Z := by
    have lo := weight_mono h.1 sub
    have hi : weight w (Y ∪ Z) + weight w (Y ∩ Z) =
        weight w Y + weight w Z := sum_union_inter
    have nn : 0 ≤ weight w (Y ∩ Z) := sum_nonneg fun i _ => h.1 i
    omega
  have by' : 3*weight w Y + w x < ∑ i, w i := k.reverse.response_inter h xy
  have bz : 3*weight w Z + w x < ∑ i, w i := k.reverse.response_inter h xz
  have gap : evalRow (rev r) w x < ∑ i, w i := by
    have f : evalRow (rev r) w x = 3*weight w (I x)+w x-∑ i, w i :=
      formula _ _ _
    have := h.1 x
    omega
  have eq : (∑ i, w i)*a = p x * evalRow (rev r) w x := by
    have d := duality r p w
    simp only [l.out,←sum_mul] at d
    rw [d,sum_eq_single x]
    · intro i _ e
      rw [h.2.2 i e,mul_zero]
    simp
  have strict := mul_lt_mul_of_pos_left gap l.pos
  rw [mul_comm a (∑ i, w i),eq] at strict
  exact lt_of_mul_lt_mul_right strict h.2.1.le

end
end Triangle.Strict
