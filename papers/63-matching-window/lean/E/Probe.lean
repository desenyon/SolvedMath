module
public import E.Gain

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical
variable {F G I : Type} [AddCommGroup G] [Fintype G] [Field F]

def Separate (F : Type) [Field F] (v : I → G) (s : Finset I) :=
  ∀ i ∈ s, ∃ y : G →+ F, y (v i) ≠ 0 ∧ ∀ j ∈ s, j ≠ i → y (v j) = 0

def sepProbe (v : I → G) (s : Finset I) (a b : ℝ) (x : G) :=
  ∑ χ : CharF G, (χ x).re * ∏ i ∈ s, (a + b*(χ (v i)).re)

theorem cosine_shift (χ : CharF G) (x y : G) :
    (χ x).re * (χ y).re = ((χ (x+y)).re + (χ (x-y)).re)/2 := by
  rw [sub_eq_add_neg,χ.map_add_eq_mul,χ.map_add_eq_mul,χ.map_neg_eq_inv,
    χ.inv_apply_eq_conj,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem sep_step (v : I → G) (s : Finset I) (a b : ℝ) (x : G) {i : I} (h : i ∉ s) :
    sepProbe v (insert i s) a b x = a * sepProbe v s a b x +
    b / 2 * (sepProbe v s a b (x+v i) + sepProbe v s a b (x-v i)) := by
  simp only [sepProbe,prod_insert h,← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro χ _
  rw [← mul_assoc,mul_add,← mul_assoc (χ x).re b,mul_right_comm (χ x).re b,cosine_shift]
  ring

theorem sep_total (v : I → G) (s : Finset I) (a b : ℝ) (h : Separate F v s) :
    sepProbe v s a b 0 = size G * a ^ s.card := by
  have van (t : Finset I) (x : G) (y : G →+ F) (e : y x ≠ 0)
      (r : ∀ j ∈ t, y (v j) = 0) : sepProbe v t a b x = 0 := by
    induction t using Finset.induction_on generalizing x with
    | empty =>
      have u : x ≠ 0 := by intro w; rw [w,map_zero] at e; contradiction
      simp only [sepProbe,prod_empty,mul_one,orth,no u,mul_zero]
    | @insert i t hi ih =>
      have z := r i (mem_insert_self i t)
      have w := fun j (hj : j ∈ t) => r j (mem_insert_of_mem hj)
      rw [sep_step _ _ _ _ _ hi,ih x e w,ih _ (by rwa [map_add,z,_root_.add_zero]) w,
        ih _ (by rwa [map_sub,z,sub_zero]) w]
      ring
  induction s using Finset.induction_on with
  | empty => simp [sepProbe,size,AddChar.card_eq]
  | @insert i s hi ih =>
    obtain ⟨y,g,t⟩ := h i (mem_insert_self _ _)
    have d : ∀ j ∈ s, y (v j) = 0 :=
      fun j hj => t j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have ht : Separate F v s := by
      intro j hj
      obtain ⟨f,hf,z⟩ := h j (mem_insert_of_mem hj)
      exact ⟨f,hf,fun k hk => z k (mem_insert_of_mem hk)⟩
    rw [sep_step _ _ _ _ _ hi,ih ht,zero_add,zero_sub,van s _ y g d,
      van s _ y (by rwa [map_neg,neg_ne_zero]) d,card_insert_of_notMem hi,pow_succ]
    ring

variable {n m k : ℕ}

theorem pivot_sep {A : Arr F n m} (h : ¬Bad A) (e : m+(k+1)=n) :
    ∃ S : Finset (Fin n), S.card = k+1 ∧ Separate F (feat A) S := by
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
  intro i hi
  let z : Row n (m+1) := ⟨add i r,add_inj hr (avoid i hi)⟩
  let y : (Row n (m+1) → F) →+ F := ⟨⟨fun f => f z,rfl⟩,fun _ _ => rfl⟩
  refine ⟨y,?_,?_⟩
  · change minor (add (basisAt i) A) (add i r) ≠ 0
    rwa [basis_head A (avoid i hi)]
  intro j hj ne
  change minor (add (basisAt j) A) (add i r) = 0
  apply basis_miss
  intro l
  cases l using Fin.cases
  · exact ne
  rw [add_succ]
  exact avoid j hj _
