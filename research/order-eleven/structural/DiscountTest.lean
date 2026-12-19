import Positive
import Absorption

/-!
Test arbitrary nonnegative discounts on vertices with no predecessor
in common with x and no edge into x. Normalize the discounts so that
every surviving predecessor of x has zero surplus after deleting x.
If all other surviving rows had nonnegative surplus then rigidity
would make all of them tight. The proper-set test prevents this.
-/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x : V}
  {p q w : V → ℤ} {a : ℤ} {D : Finset V}

theorem Least.unshared_test (k : Least r) (l : Levels r p q a)
    (nx : x ∉ D) (back : ∀ j ∈ D, ¬r j x)
    (no : ∀ i, r i x → ∀ j ∈ D, ¬r i j)
    (nn : ∀ j, 0 ≤ w j) (offD : ∀ j, j ∉ D → w j = 0)
    (pos : 0 < ∑ j, w j)
    (cap : ∀ j ∈ D, (2*p x-a)*w j < (∑ i, w i)*p j) :
    ∃ i, i ≠ x ∧ ¬r i x ∧ (∑ j, w j)*(a+p x) < (2*p x-a)*evalRow r w i := by
  let s := ∑ i, w i
  let t := 2*p x-a
  have tp : 0 < t := sub_pos.mpr (k.strict_half l x)
  have ne : D.Nonempty := by
    by_contra hn
    have g : ∑ i, w i = 0 := sum_eq_zero fun i _ =>
      offD i (fun h => hn ⟨i,h⟩)
    exact pos.ne' g
  have proper : D ≠ univ := fun e => nx (e.symm ▸ mem_univ x)
  obtain ⟨y,hy,low⟩ := k.weak_proper ne proper nn
  have ly : evalRow r w y ≤ 0 := by
    have eq : ∑ i ∈ D, coeff r y i * w i = evalRow r w y :=
      sum_subset (subset_univ _) fun j _ hj => by rw [offD j hj,mul_zero]
    exact eq ▸ low
  let f := fun j => 1*(s*p j + (-t)*w j) + (-(s*p x))*atom x 1 j
  have zero : f x = 0 := by simp [f,offD x nx,atom]
  have fp (i) (ni : i ≠ x) : 0 < f i := by
    simp only [f,atom,ite_eq_right (Ne.symm ni),mul_zero,one_mul,neg_mul,neg_zero,add_zero]
    by_cases h : i ∈ D
    · have z : t*w i < s*p i := cap i h
      omega
    simp only [offD i h,mul_zero,neg_zero,add_zero]
    exact mul_pos pos (l.left i)
  have raw (i) : evalRow r f i = s*a - t*evalRow r w i - s*p x * coeff r i x := by
    unfold f
    rw [combine,combine,test,l.out,one_mul,neg_mul,neg_mul,sub_eq_add_neg,sub_eq_add_neg]
  have outside (i) (ni : i ≠ x) (miss : ¬r i x) :
      evalRow r f i = s*(a+p x) - t*evalRow r w i := by
    rw [raw,off ni,missed.mpr miss]
    ring
  have yin : y ≠ x := fun e => nx (e ▸ hy)
  have yp : 0 < evalRow r f y := by
    rw [outside y yin (back y hy)]
    have z := mul_nonpos_of_nonneg_of_nonpos tp.le ly
    exact sub_pos.mpr (z.trans_lt (mul_pos pos (add_pos l.pos (l.left x))))
  by_contra! bad
  have ok (i) (ni : i ≠ x) : 0 ≤ evalRow r f i := by
    by_cases ix : r i x
    · have wi := offD i (fun h => back i h ix)
      have sum : ∑ j ∈ firstNeighbors r i, w j = 0 := sum_eq_zero fun j hj =>
        offD j (fun h => no i ix j h (mem_firstNeighbors.mp hj))
      rw [raw,off ni,marked.mpr ix,formula,wi,sum]
      unfold s t
      exact le_of_eq (by ring)
    rw [outside i ni ix]
    exact sub_nonneg.mpr (bad i ni ix)
  exact yp.ne' (k.erase_rigid zero fp ok y yin)

theorem Least.unshared_strict (k : Least r) (l : Levels r p q a)
    (nx : x ∉ D) (back : ∀ j ∈ D, ¬r j x)
    (no : ∀ i, r i x → ∀ j ∈ D, ¬r i j) :
    a < p x ∨ a + weight p D ≤ 2*p x := by
  by_contra! bad
  let w := fun i => if i ∈ D then p i else 0
  have tp := k.strict_half l x
  have nn (j) : 0 ≤ w j := by unfold w; split <;> first | exact (l.left _).le | exact le_rfl
  have sw : ∑ i, w i = weight p D := by simp [w,weight]
  have pos : 0 < ∑ i, w i := by omega
  have cap (j) (hj : j ∈ D) : (2*p x-a)*w j < (∑ i, w i)*p j := by
    rw [show w j = p j from ite_eq_left hj]
    exact mul_lt_mul_of_pos_right (by omega) (l.left j)
  obtain ⟨i,_,_,gain⟩ := k.unshared_test l nx back no nn (fun _ h => ite_eq_right h) pos cap
  have bound : evalRow r w i ≤ 2*∑ j, w j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (nn j)
    by_cases eq : i = j
    · subst j;rw [diag k.oriented];decide
    rw [off eq]
    have := (bounds r i j).2
    omega
  have first := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*p x-a by omega)
  have second := mul_le_mul_of_nonneg_left (show (2*p x-a)*2 ≤ a+p x by omega) pos.le
  rw [←mul_assoc,mul_comm _ (∑ i, w i)] at first
  exact (not_lt.mpr (first.trans second)) gain

/-- If 2(2pₓ−a) ≤ |D|a, one row strictly exceeds |D|/2+1 hits
when membership of the row in D counts as one third of a hit. -/
theorem Least.unshared_hits (k : Least r) (l : Levels r p q a)
    (nx : x ∉ D) (back : ∀ j ∈ D, ¬r j x)
    (no : ∀ i, r i x → ∀ j ∈ D, ¬r i j)
    (size : 2*(2*p x-a) ≤ (D.card:ℤ)*a) :
    ∃ i, i ≠ x ∧ ¬r i x ∧
      3*D.card + 6 < 6*(portion r D i).card + (if i ∈ D then 2 else 0) := by
  let w := fun i => if i ∈ D then (1:ℤ) else 0
  let t := 2*p x-a
  have tp : 0 < t := sub_pos.mpr (k.strict_half l x)
  have nn (j) : 0 ≤ w j := by unfold w;split <;> decide
  have sw : ∑ i, w i = (D.card:ℤ) := by simp [w]
  have dn : 0 < (D.card:ℤ) := by
    by_contra! small
    have := mul_nonpos_of_nonpos_of_nonneg small l.pos.le
    unfold t at *
    omega
  have pos : 0 < ∑ i, w i := by omega
  have cap (j) (hj : j ∈ D) : (2*p x-a)*w j < (∑ i, w i)*p j := by
    rw [show w j = 1 from ite_eq_left hj,mul_one,sw]
    have h := mul_lt_mul_of_pos_left (k.strict_half l j) dn
    rw [mul_left_comm _ 2] at h
    omega
  obtain ⟨i,ix,miss,gain⟩ := k.unshared_test l nx back no nn (fun _ h => ite_eq_right h) pos cap
  refine ⟨i,ix,miss,?_⟩
  rw [sw] at gain
  have eq : (firstNeighbors r i).filter (· ∈ D) = portion r D i := by
    ext; simp [and_comm]
  have lhs : t*((D.card:ℤ)+6) ≤ 2*((D.card:ℤ)*(a+p x)) := by
    have e : 2*((D.card:ℤ)*(a+p x)) = t*(D.card:ℤ) + 3*((D.card:ℤ)*a) := by
      unfold t
      ring
    rw [e,mul_add]
    unfold t at *
    omega
  have rhs := mul_lt_mul_of_pos_left gain (show (0:ℤ) < 2 by decide)
  rw [mul_left_comm 2 (2*p x-a)] at rhs
  have strict : (D.card:ℤ)+6 < 2*evalRow r w i :=
    lt_of_mul_lt_mul_left (lhs.trans_lt rhs) tp.le
  rw [formula,sw] at strict
  simp only [w,sum_boole,eq] at strict
  split_ifs at * <;> omega

theorem Least.unshared_triple (k : Least r) (l : Levels r p q a)
    (nx : x ∉ D) (back : ∀ j ∈ D, ¬r j x)
    (no : ∀ i, r i x → ∀ j ∈ D, ¬r i j)
    (size : D.card = 3) (small : 4*p x ≤ 5*a) :
    ∃ i, i ≠ x ∧ ¬r i x ∧ ∀ j ∈ D, r i j := by
  have ok : 2*(2*p x-a) ≤ (D.card:ℤ)*a := by rw [size];norm_num;omega
  obtain ⟨i,ix,miss,hits⟩ := k.unshared_hits l nx back no ok
  have sub : portion r D i ⊆ D := filter_subset _ _
  have eq := eq_of_subset_of_card_le sub (by split at hits <;> omega)
  exact ⟨i,ix,miss,fun j hj => (mem_portion.mp (eq.symm ▸ hj : j ∈ portion r D i)).2⟩

end
end Triangle.Strict
