module
public import E.Transform
public import E.Features

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def hitCost (v : I → G) (i : I) :=
  ∑ χ : CharF G, amp v χ * ind (χ (v i) ≠ 1)

omit [Fintype G] [AddCommGroup G] in
theorem hist_witness {v : I → G} {z : G} (h : hist v z ≠ 0) : ∃ i, v i = z := by
  by_contra! a
  exact h (by simp [hist,a])

theorem pair_gain (v : I → G) (i j : I)
    (avoid : ∀ a b c d, v b = v a + v i → v c = v a + v j → v d = v b + v j → False) :
    size G * hits v ≤ 16 * (hitCost v i + hitCost v j) := by
  have diff (z : G) : (hist v z)^2 ≤ 2 * ((hist v z - hist v (z+v i))^2 +
      (hist v z - hist v (z+v j))^2 + (hist v (z+v i) - hist v (z+v i+v j))^2) := by
    have a := sq_nonneg (hist v z - hist v (z+v i))
    have b := sq_nonneg (hist v z - hist v (z+v j))
    have c := sq_nonneg (hist v (z+v i) - hist v (z+v i+v j))
    by_cases t : hist v z = 0
    · rw [t] at *; nlinarith
    by_cases u : hist v (z+v i) = 0
    · rw [u] at *; nlinarith
    by_cases w : hist v (z+v j) = 0
    · rw [w] at *; nlinarith
    by_cases r : hist v (z+v i+v j) = 0
    · rw [r]; nlinarith [sq_nonneg (hist v z - 2*hist v (z+v i))]
    obtain ⟨k,hk⟩ := hist_witness t
    obtain ⟨l,hl⟩ := hist_witness u
    obtain ⟨m,hm⟩ := hist_witness w
    obtain ⟨n,hn⟩ := hist_witness r
    exact (avoid k l m n (by rw [hk,hl]) (by rw [hk,hm]) (by rw [hl,hn])).elim
  have d := sum_le_sum (s:=univ) fun z _ => diff z
  have tr : ∑ z, (hist v (z+v i) - hist v (z+v i+v j))^2 = jump v (v j) :=
    Equiv.sum_comp (Equiv.addRight (v i)) (fun z => (hist v z - hist v (z+v j))^2)
  rw [hist_sum,← mul_sum,sum_add_distrib,sum_add_distrib,tr] at d
  change hits v ≤ 2 * (jump v (v i) + jump v (v j) + jump v (v j)) at d
  have p : 0 ≤ jump v (v i) := sum_nonneg fun _ _ => sq_nonneg _
  have h := (size_pos G).le
  unfold hitCost
  linarith only [mul_le_mul_of_nonneg_left d h, mul_nonneg h p,jump_le v (v i),jump_le v (v j)]

variable {F : Type} [Field F] [Fintype F] {n m k : ℕ}

theorem pivot_gain (odd : (2:F) ≠ 0) {A : Arr F n m} (h : ¬Bad A) (e : m+(k+1)=n) :
    ∃ S : Finset (Fin n), S.card = k+1 ∧
      k * (size (Row n (m+1) → F) * hits (feat A)) ≤ 32 * ∑ i ∈ S, hitCost (feat A) i := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,g⟩ := h
  let S := univ \ univ.image r
  have a : S.card = k+1 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hr,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  refine ⟨S,a,?_⟩
  have avoid (i) (hi : i ∈ S) (l) : i ≠ r l := fun w =>
    (mem_sdiff.mp hi).2 (mem_image.mpr ⟨l,mem_univ _,w.symm⟩)
  obtain ⟨i,hi,low⟩ := exists_min_image S (hitCost (feat A)) (card_pos.mp (by omega))
  have b (j) (hj : j ∈ S.erase i) :
      size (Row n (m+1) → F) * hits (feat A) ≤ 32 * hitCost (feat A) j := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have inj : Injective (add j (add i r)) := by
      apply add_inj (add_inj hr (avoid i hi))
      intro x
      cases x using Fin.cases
      · exact ne
      exact avoid j hj _
    let t : Row n (m+2) := ⟨_,inj⟩
    have u : block A t j i ≠ 0 := by
      change minor (add (basisAt j) (add (basisAt i) A)) (add j (add i r)) ≠ 0
      have hj' (x) : j ≠ add i r x := by
        cases x using Fin.cases
        · exact ne
        exact avoid j hj _
      rw [basis_head _ hj',basis_head _ (avoid i hi)]
      exact g
    have v := pair_gain (feat A) j i (fun _ _ _ _ => no_quad odd A t u)
    linarith only [v,low j hj]
  have w := sum_le_sum b
  rw [sum_const,card_erase_of_mem hi,a,Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum] at w
  refine w.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun i _ _ => ?_)) (by norm_num))
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ind_nonneg _)
