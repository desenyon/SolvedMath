module
public import M.Lieb

@[expose] public section
noncomputable section
namespace Bases
open Equiv Finset Modulus Sum
open scoped ComplexConjugate

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def step : Option (I × J) → Perm (I ⊕ J)
  | none => 1
  | some (i,j) => swap (inl i) (inr j)

def route (a : Option (I × J) × (Perm I × Perm J)) :=
  step a.1 * blocks a.2

theorem route_side (a : Option (I × J)) (g : Perm I × Perm J) (x : I ⊕ J) :
    ((route (a,g)).symm x).isLeft = (step a x).isLeft := by
  have he : (step a).symm x = step a x := by
    rcases a with _|⟨i,j⟩ <;> rfl
  change ((blocks g).symm ((step a).symm x)).isLeft = _
  rw [he]
  cases step a x <;> rfl

theorem step_inj (a b : Option (I × J)) (h : ∀ x, (step a x).isLeft = (step b x).isLeft) :
    a = b := by
  rcases a with _|⟨i,j⟩ <;> rcases b with _|⟨u,v⟩
  · rfl
  · simpa [step] using h (inl u)
  · simpa [step] using h (inl i)
  have e : i = u := by
    by_contra ne
    have t : (inl i : I ⊕ J) ≠ inl u := by simpa
    simpa [step,swap_apply_of_ne_of_ne t (show (inl i : I ⊕ J) ≠ inr v by simp)] using h (inl i)
  have f : j = v := by
    by_contra ne
    have t : (inr j : I ⊕ J) ≠ inr v := by simpa
    simpa [step,swap_apply_of_ne_of_ne (show (inr j : I ⊕ J) ≠ inl u by simp) t] using h (inr j)
  rw [e,f]

theorem route_inj : Function.Injective (route (I:=I) (J:=J)) := by
  rintro ⟨a,g⟩ ⟨b,k⟩ h
  have e := step_inj a b (fun x => by rw [←route_side a g,←route_side b k,h])
  subst b
  have he : g = k := blocks_inj (mul_left_cancel (show step a * blocks g = step a * blocks k from h))
  rw [he]

variable [Fintype I] [Fintype J]

theorem single_full : Function.Surjective (route (I:=Unit) (J:=J)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
  refine ⟨route_inj,?_⟩
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_perm,Fintype.card_sum,
    Fintype.card_unit,Nat.factorial_one,one_mul]
  rw [add_comm 1,Nat.factorial_succ]

variable {D : Type} [Fintype D] [Nonempty D]

def part (F : (I ⊕ J → D) → ℂ) (σ : Perm (I ⊕ J)) : ℝ :=
  (∑ x, conj (project blocks F x)*project blocks F (x ∘ σ)).re

def cutSum (F : (I ⊕ J → D) → ℂ) :=
  ∑ c, part F (step c)

omit [Nonempty D] in
theorem mass_scale (F : (I ⊕ J → D) → ℂ) :
    ∑ σ, part F σ =
      ((Fintype.card (Perm I × Perm J):ℝ))^2 * (symmSum F).re := by
  have h := congrArg Complex.re (full_scale blocks F)
  rw [symmSum_expand,Complex.re_sum] at h
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    sq,mul_assoc] using! h

omit [Nonempty D] in
theorem routed (F : (I → D) → ℂ) (G : (J → D) → ℂ) :
    ∑ t, part (separate F G) (route t) =
      (Fintype.card (Perm I × Perm J):ℝ) * cutSum (separate F G) := by
  have e (c : Option (I × J)) (g : Perm I × Perm J) :
      part (separate F G) (route (c,g)) = part (separate F G) (step c) := by
    unfold part
    congr 1
    apply sum_congr rfl
    intro x _
    exact congrArg (conj (project blocks (separate F G) x) * ·)
      (block_inv F G g (x ∘ step c))
  rw [Fintype.sum_prod_type]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,cutSum,mul_sum]

theorem part_pos (F : (I → D) → ℂ) (G : (J → D) → ℂ) (σ : Perm (I ⊕ J)) :
    0 ≤ part (separate F G) σ := by
  obtain ⟨τ,γ,h,he⟩ := block_factor σ
  have e (x : I ⊕ J → D) : project blocks (separate F G) (x ∘ σ) =
      project blocks (separate F G) (x ∘ τ) := by
    have eq : x ∘ σ = (x ∘ τ) ∘ blocks γ := by
      funext i
      exact congrArg x (he i)
    rw [eq,block_inv]
  unfold part
  simp only [e]
  rw [factor_project]
  exact cross_pos _ _ h

theorem first_cuts (F : (I → D) → ℂ) (G : (J → D) → ℂ) :
    cutSum (separate F G) ≤ (Fintype.card (Perm I × Perm J):ℝ) * (symmSum (separate F G)).re := by
  have h := sum_le_univ_sum_of_nonneg (s:=univ.image route) (part_pos F G)
  rw [sum_image route_inj.injOn,routed,mass_scale,sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Fintype.card_pos)

omit [Nonempty D] in
theorem single_cuts (F : (Unit → D) → ℂ) (G : (J → D) → ℂ) :
    cutSum (separate F G) = (Fintype.card (Perm Unit × Perm J):ℝ) * (symmSum (separate F G)).re := by
  have h := Fintype.sum_equiv (Equiv.ofBijective route ⟨route_inj,single_full⟩)
    (fun t => part (separate F G) (route t)) (part (separate F G)) (fun _ => rfl)
  rw [routed,mass_scale,sq,mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=Perm Unit × Perm J)).ne') h

end Bases
