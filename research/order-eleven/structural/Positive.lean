import Neutrals

/-!
An integer response with one exceptional row is positive away from
that row. If an ordinary coordinate vanished then the equations
modulo three would allow division of the entire response by three.
This gives a strict form of signed reflection and a rigidity theorem
for the graph obtained by deleting one vertex.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q w : V → ℤ} {a : ℤ}

theorem Response.positive_off (h : Response r x w) (ne : y ≠ x) : 0 < w y := by
  by_contra! bad
  have zero : w y = 0 := le_antisymm bad (h.1 y)
  let P := fun n : ℕ => ∃ z, Response r x z ∧ z y = 0 ∧ (evalRow r z x).toNat = n
  have ex : ∃ n, P n := ⟨_,w,h,zero,rfl⟩
  obtain ⟨z,hz,zy,eq⟩ := Nat.find_spec ex
  let u := fun i => z i / 3
  have base := hz.2.2 y ne
  rw [formula,zy] at base
  have off (i) (ni : i ≠ x) : z i = 3*u i := by
    have row := hz.2.2 i ni
    rw [formula] at row
    unfold u
    omega
  have rest : ∑ i ∈ univ.erase x, z i = 3 * ∑ i ∈ univ.erase x, u i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => off i (mem_erase.mp hi).1
  have all (i) : z i = 3*u i := by
    by_cases e : i = x
    · subst i
      have total := sum_erase_add univ z (mem_univ x)
      unfold u
      omega
    exact off i e
  have div (i) : evalRow r z i = 3*evalRow r u i := by
    conv => lhs; rw [show z = fun j => 3*u j from funext all]
    exact scale _ _ _ _
  have hu : Response r x u := by
    refine ⟨fun i => ?_,?_,fun i ni => ?_⟩
    · have := hz.1 i
      have := all i
      omega
    · have := hz.2.1
      have := div x
      omega
    have := hz.2.2 i ni
    have := div i
    omega
  have uy : u y = 0 := by have := all y; omega
  have minimal := Nat.find_min' ex (show P (evalRow r u x).toNat from ⟨u,hu,uy,rfl⟩)
  have := div x
  have := hu.2.1
  omega

/-- A strict surplus in one row forces positive weight at every other
coordinate, even for a signed input vector. -/
theorem Reflects.positive_off (f : Reflects r) (non : ∀ i, 0 ≤ evalRow r w i)
    (pos : 0 < evalRow r w y) (ne : y ≠ x) : 0 < w x := by
  obtain ⟨z,hz⟩ := f.reverse.response x
  have gt := mul_pos (hz.positive_off ne) pos
  have sum : 0 < ∑ i, z i * evalRow r w i :=
    gt.trans_le (single_le_sum (f := fun i => z i * evalRow r w i)
      (fun i _ => mul_nonneg (hz.1 i) (non i)) (mem_univ y))
  rw [duality r w z,sum_eq_single x] at sum
  · exact pos_of_mul_pos_left sum hz.2.1.le
  · intro i _ ni
    rw [hz.2.2 i ni,mul_zero]
  simp

theorem Least.strict_half (k : Least r) (l : Levels r p q a) (x : V) :
    a < 2*p x := by
  let w := fun j => 2*p j + (-a)*atom x 1 j
  have out (i) : evalRow r w i = 2*a - a*coeff r i x := by
    unfold w
    rw [combine,test,l.out,neg_mul,sub_eq_add_neg]
  have non (i) : 0 ≤ evalRow r w i := by
    have bound : coeff r i x ≤ 2 := by
      by_cases eq : i = x
      · subst i;rw [diag k.oriented];decide
      rw [off eq]
      have := (bounds r i x).2
      omega
    rw [out]
    have := mul_le_mul_of_nonneg_left bound l.pos.le
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (k.good.out x)
  have xy := mem_firstNeighbors.mp hy
  have ne := (different k.oriented xy).symm
  have pos : 0 < evalRow r w y := by
    rw [out,off ne,missed.mpr (k.oriented.asymmetric xy)]
    norm_num
    have := l.pos
    omega
  have := k.reflects.positive_off non pos ne
  simp [w,atom] at this
  omega

/-- On deleting x, a positive assignment with all remaining surpluses
nonnegative has every remaining surplus equal to zero. The zero
coordinate at x lets us use the original full-size matrix. -/
theorem Least.erase_rigid (k : Least r) (wx : w x = 0)
    (wp : ∀ i, i ≠ x → 0 < w i) (non : ∀ i, i ≠ x → 0 ≤ evalRow r w i)
    (y : V) (ne : y ≠ x) : evalRow r w y = 0 := by
  obtain ⟨z,hz⟩ := k.reflects.response x
  by_cases zero : z x = 0
  · -- Raise the exceptional row without changing the deleted coordinate.
    have row := hz.2.1
    let t := max 0 (-evalRow r w x)
    let v := fun i => 1*w i + t*z i
    have same (i) (ni : i ≠ x) : evalRow r v i = evalRow r w i := by
      unfold v
      rw [combine,hz.2.2 i ni,mul_zero,add_zero,one_mul]
    have ok (i) : 0 ≤ evalRow r v i := by
      by_cases eq : i = x
      · subst i
        have gt := mul_le_mul_of_nonneg_left (show 1 ≤ evalRow r z x by omega)
          (show 0 ≤ t from le_max_left _ _)
        unfold v
        rw [combine,one_mul]
        unfold t at *
        omega
      rw [same _ eq]
      exact non i eq
    refine le_antisymm (le_of_not_gt ?_) (non y ne)
    intro pos
    have ht := k.reflects.positive_off ok ((same _ ne).symm ▸ pos : 0 < evalRow r v y) ne
    simp [v,wx,zero] at ht
  -- Otherwise the response cancels the x-coordinate of a feasible
  -- vector. Add enough of w to remove any negative entries.
  obtain ⟨p,hp,good⟩ := k.good
  have zx : 0 < z x := lt_of_le_of_ne (hz.1 x) (Ne.symm zero)
  let t := p x * ∑ i, z i
  have tp : 0 ≤ t := mul_nonneg (hp x).le (sum_nonneg fun i _ => hz.1 i)
  let c := fun i => z x * p i + (-(p x))*z i
  let v := fun i => t*w i + 1*c i
  have vx : v x = 0 := by unfold v c; rw [wx]; ring
  have nn (i) : 0 ≤ v i := by
    by_cases e : i = x
    · rw [e,vx]
    have li := mul_le_mul_of_nonneg_left (show z i ≤ ∑ j, z j from
      single_le_sum (f := z) (fun j _ => hz.1 j) (mem_univ i)) (hp x).le
    have lw := mul_le_mul_of_nonneg_left (show 1 ≤ w i from wp i e) tp
    have lp := mul_pos zx (hp i)
    unfold v c
    rw [neg_mul,one_mul]
    unfold t at *
    omega
  have gain (i) (ni : i ≠ x) : 0 < evalRow r v i := by
    unfold v c
    rw [combine,combine,hz.2.2 _ ni,mul_zero,add_zero,one_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg tp (non i ni)) (mul_pos zx (good i))
  let S := univ.erase x
  have hs : S.Nonempty := ⟨y,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have proper : S ≠ univ := by
    intro e
    have t : x ∈ S := e.symm ▸ mem_univ x
    exact (mem_erase.mp t).1 rfl
  obtain ⟨i,hi,low⟩ := k.weak_proper hs proper nn
  have pos := gain i (mem_erase.mp hi).1
  unfold evalRow at pos
  rw [← sum_erase_add _ _ (mem_univ x),vx,mul_zero,add_zero] at pos
  exact (not_lt.mpr low pos).elim

end
end Triangle.Strict
