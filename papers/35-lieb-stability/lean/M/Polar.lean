module
public import M.Witness
@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset RCLike
variable {𝕜 : Type} [RCLike 𝕜] {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

def polynomial (u : I → D → 𝕜) (x : D → 𝕜) := ∏ i, form (u i) x

def test (F : (I → D) → 𝕜) (y : I → D → 𝕜) := ∑ x, F x * word y x

theorem diagonal_test (u : I → D → 𝕜) (x : D → 𝕜) :
    test (project id (word u)) (fun _ => x) = Fintype.card (Perm I) * polynomial u x := by
  unfold test project
  simp only [id_eq,sum_mul]
  rw [sum_comm,←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_congr rfl
  intro σ _
  unfold polynomial form
  rw [Fintype.prod_sum (κ:=fun _ => D)]
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl D))
  intro a
  change word u (a ∘ σ) * (∏ i, x (a i)) = ∏ i, u i (a (σ i)) * x (a (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => x (a i))]
  rfl

theorem test_permute (F : (I → D) → 𝕜) (y : I → D → 𝕜) (σ : Perm I) :
    test (project id F) y = test (project id F) (y ∘ σ) := by
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl D))
  intro a
  change _ = project id F (a ∘ σ) * (∏ i, y (σ i) (a (σ i)))
  rw [full_invariant,Equiv.prod_comp σ (fun i => y i (a i))]
  rfl

def size {S : Type} [Fintype S] (X : Matrix S D 𝕜) (z : D → 𝕜) :=
  ∑ s, ‖form (X s) z‖

omit [DecidableEq I] in
theorem size_nonneg {S : Type} [Fintype S] (X : Matrix S D 𝕜) (z : D → 𝕜) :
    0 ≤ size X z := sum_nonneg (fun _ _ => norm_nonneg _)

theorem test_step (F : (Option I → D) → 𝕜) (a b : Option I → D → 𝕜)
    {M : ℝ} (ha : ∀ i, box M (a i))
    (he : ∀ i, a (some i) = b (some i)) (t : 𝕜) (z : D → 𝕜)
    (hd : ∀ d, a none d - b none d = t * z d) :
    ‖test F a - test F b‖ ≤ (‖t‖ * M ^ Fintype.card I) * size (slices F) z := by
  let m := fun s : I → D => ∏ i, a (some i) (s i)
  have e : test F a - test F b =
      ∑ s, (t * m s) * form (slices F s) z := by
    unfold test
    rw [← sum_sub_distrib, ← (splitOpt I D).symm.sum_comp,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    rw [form,mul_sum]
    apply sum_congr rfl
    intro d _
    change slices F s d * word a (fun i => i.elim d s) -
      slices F s d * word b (fun i => i.elim d s) = _
    unfold word
    rw [Fintype.prod_option,Fintype.prod_option]
    simp only [← he,Option.elim_some,Option.elim_none]
    unfold m
    rw [← mul_sub, ← sub_mul, hd]
    ring
  rw [e,size,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro s _
  rw [norm_mul,norm_mul]
  gcongr
  unfold m
  rw [norm_prod,← card_univ]
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha _ _)

theorem telescope (u : Option I → D → 𝕜) {M : ℝ} {a b : D → 𝕜} (ha : box M a)
    (hb : box M b) (t : 𝕜) (z : D → 𝕜) (hd : ∀ d, a d - b d = t * z d) :
    ‖polynomial u a - polynomial u b‖ ≤
      (Fintype.card (Option I) * (‖t‖ * M ^ Fintype.card I)) * size (flatten u) z := by
  let F := project id (word u)
  let w := fun (s : Finset (Option I)) i => if i ∈ s then a else b
  let L := ‖t‖ * M ^ Fintype.card I * size (flatten u) z
  have h (s : Finset (Option I)) : ‖test F (w s) - test F (fun _ => b)‖ ≤ s.card * L := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have h1 : ‖test F (w (insert i s)) - test F (w s)‖ ≤ L := by
        let σ := Equiv.swap (none : Option I) i
        unfold F
        rw [test_permute _ _ σ,test_permute _ (w s) σ]
        refine test_step _ _ _ ?_ ?_ t z ?_
        · intro j
          simp only [Function.comp_apply,w]
          split
          · exact ha
          · exact hb
        · intro j
          have hne : σ (some j) ≠ i := by
            rw [← show σ none = i from swap_apply_left _ _] -- the swap is injective
            exact σ.injective.ne (by simp)
          simp [w,hne]
        · intro d
          simpa [w,σ,hi] using hd d
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (test F (w s)) _).trans (add_le_add h1 ih)
  have h0 := h univ
  simp only [F,w,mem_univ,ite_true,diagonal_test,← mul_sub,norm_mul,RCLike.norm_natCast,card_univ] at h0
  rw [mul_assoc (Fintype.card (Option I) : ℝ)]
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast
    (Fintype.card_pos (α:=Perm (Option I))))) h0

end Modulus
