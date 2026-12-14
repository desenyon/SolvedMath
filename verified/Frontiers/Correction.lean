import Frontiers.Paired
noncomputable section
namespace Four
open Stars Finset Ice
variable {E : Type} [DecidableEq E] [Fintype E]

def diffProd (s : Finset E) (x y : Signs E) := ∏ i ∈ s, (sgn (x i) - sgn (y i))

omit [DecidableEq E] [Fintype E] in
lemma H_formula (s : Finset E) (x y : Signs E) :
    H s x y = 4 * red s x * red s y + (if s.card = 4 then 1/16 else 0) * diffProd s x y := by
  unfold H
  by_cases h : s.card = 4
  · rw [if_pos h]
    by_cases a : ∀ e ∈ s, x e ≠ y e
    · have v (i) (hi : i ∈ s) : shift x y i = true ∧
          sgn (x i) - sgn (y i) = 2 * (if x i then (-1:ℝ) else 1) := by
        have q := a i hi
        cases m : x i <;> cases n : y i <;> norm_num [m,n,sgn,shift] at *
      have e : ones s (shift x y) = 4 := by
        unfold ones;rw [filter_true_of_mem (fun i hi => (v i hi).1),h]
      rw [if_pos ⟨h,e⟩,diffProd,prod_congr rfl (fun i hi => (v i hi).2),
        prod_mul_distrib,prod_const,h,← prod_filter, prod_const]
      unfold ones;ring
    push_neg at a
    obtain ⟨i,hi,he⟩ := a
    have no : ones s (shift x y) ≠ 4 := by
      have z : i ∉ s.filter (fun j => shift x y j = true) := by simp [shift,he]
      have l := card_lt_card (show s.filter (fun j => shift x y j = true) ⊂ s from
        ⟨filter_subset _ _,fun t => z (t hi)⟩)
      unfold ones;omega
    have e : diffProd s x y = 0 := prod_eq_zero hi (by rw [he,sub_self])
    simp [e,no]
  · simp [h]

omit [DecidableEq E] [Fintype E] in
lemma H_local (s : Finset E) (x y a b : Signs E) (hx : ∀ i ∈ s, x i = a i)
    (hy : ∀ i ∈ s, y i = b i) : H s x y = H s a b := by
  have u : ones s x = ones s a := congrArg card (filter_congr (fun i hi => by rw [hx i hi]))
  have v : ones s y = ones s b := congrArg card (filter_congr (fun i hi => by rw [hy i hi]))
  have w : diffProd s x y = diffProd s a b :=
    prod_congr rfl fun i hi => by rw [hx i hi,hy i hi]
  rw [H_formula,H_formula,w];simp only [red,u,v]

lemma pair_out (s u v : Finset E) (f : Signs E → Signs E → ℝ)
    (hf : ∀ x y a b, (∀ i ∈ s, x i = a i) → (∀ i ∈ s, y i = b i) → f x y = f a b)
    (h : ¬(u ⊆ s ∧ v ⊆ s)) : pairCoeff f u v = 0 := by
  have t (a) (e : E) (he : e ∉ s) (i : E) (hi : i ∈ s) : Stars.flip e a i = a i := by
    have z : i ≠ e := by rintro rfl;contradiction
    simp [Stars.flip,shift,z]
  have q : pairCoeff f u v = coeff (fun x => coeff (f x) v) u := by
    unfold pairCoeff coeff;apply Stars.cong;intro x
    rw [← av_rmul];apply Stars.cong;intro;ring
  rw [q]
  by_cases a : u ⊆ s
  · obtain ⟨e,he,z⟩ := not_subset.mp (fun hv => h ⟨a,hv⟩ : ¬ v ⊆ s)
    have l (x) : coeff (f x) v = 0 := outside _ _ he fun y => hf _ _ _ _ (fun _ _ => rfl) (t y e z)
    simp_rw [l];simp [coeff]
  obtain ⟨e,he,z⟩ := not_subset.mp a
  apply outside _ _ he;intro x
  rw [show f (Stars.flip e x) = f x from funext fun y => hf _ _ _ _ (t x e z) (fun _ _ => rfl)]

lemma diff_coeff (s u v : Finset E) (hu : u ⊆ s) (hv : v ⊆ s) :
    pairCoeff (diffProd s) u v = 0 ∨
    (u.card + v.card = s.card ∧ pairCoeff (diffProd s) u v = (-1:ℝ)^v.card) := by
  unfold diffProd
  rw [factorCoeff s u v hu hv (fun _ x y => sgn x - sgn y)]
  by_cases h : ∀ i ∈ s, i ∈ u ↔ i ∉ v
  · right
    have e : u = s \ v := by
      ext i; by_cases a : i ∈ s
      · simp [a,h i a]
      · have z : i ∉ u := fun b => a (hu b)
        simp [z,a]
    refine ⟨by rw [e,card_sdiff_add_card_eq_card hv],?_⟩
    have b : (∏ i ∈ s, (if i ∈ v then (-1:ℝ) else 1)) = (-1:ℝ)^v.card := by
      rw [← prod_filter,show s.filter (· ∈ v) = v by ext i;simp;exact fun t => hv t,prod_const]
    rw [← b]
    apply prod_congr rfl;intro i hi
    by_cases m : i ∈ v <;> norm_num [h i hi,m,av_bool,sgn]
  · left;push_neg at h
    obtain ⟨i,hi,h⟩ := h
    apply prod_eq_zero hi
    by_cases a : i ∈ u <;> by_cases b : i ∈ v <;> norm_num [a,b,av_bool,sgn] at *

lemma H_coeff (s u v : Finset E) :
    pairCoeff (H s) u v = 4 * coeff (red s) u * coeff (red s) v +
      (if s.card = 4 then 1/16 else 0) * pairCoeff (diffProd s) u v := by
  have e (x y) : H s x y * (chi u x * chi v y) = 4 * (red s x * chi u x) *
      (red s y * chi v y) + (if s.card = 4 then 1/16 else 0) *
      (diffProd s x y * (chi u x * chi v y)) := by rw [H_formula];ring
  unfold pairCoeff coeff
  simp_rw [e,av_add,av_mul,av_rmul,av_mul]
end Four
