module
public import M.Bound
public import M.Groups

@[expose] public section
noncomputable section
namespace Bases
open Modulus Finset Matrix Equiv
open scoped ComplexOrder
variable (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def pairs : Matrix (I × C) (I × C) ℂ := Matrix.of fun i j => if i.1 = j.1 then 1 else 0

omit [DecidableEq C] in
theorem pairs_psd : (pairs I C).PosSemidef := by
  let V : Matrix I (I × C) ℂ := Matrix.of fun i j => if i = j.1 then 1 else 0
  have e : pairs I C = Vᴴ * V := by
    ext i j : 1
    simp [pairs,V,Matrix.mul_apply,eq_comm]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype I] [DecidableEq I] [DecidableEq C] in
theorem fiber_range (σ : Perm (I × C)) (h : ∀ x, (σ x).1 = x.1) :
    ∃ f : I → Perm C, prodShear (Equiv.refl I) f = σ := by
  let q (i : I) (a : C) := (σ (i,a)).2
  have hq (i : I) : Function.Bijective (q i) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_,rfl⟩
    intro a b hab
    have e : σ (i,a) = σ (i,b) := Prod.ext ((h _).trans (h (i,b)).symm) hab
    exact congrArg Prod.snd (σ.injective e)
  refine ⟨fun i => Equiv.ofBijective _ (hq i),?_⟩
  ext x : 1
  exact Prod.ext (h x).symm rfl

theorem pairs_per (hc : Fintype.card C = 2) :
    (pairs I C).permanent = 2 ^ Fintype.card I := by
  let e : (I → Perm C) → Perm (I × C) := fun f => prodShear (Equiv.refl I) f
  have hi : Function.Injective e := by
    intro f g he
    funext i
    ext a : 1
    exact congrArg (fun σ : Perm (I × C) => (σ (i,a)).2) he
  have h := Fintype.sum_of_injective e hi (fun _ => (1:ℂ))
    (fun σ => ∏ x, pairs I C (σ x) x) (by
      intro σ hσ
      have he : ¬ ∀ x, (σ x).1 = x.1 := fun hx => hσ (fiber_range I C σ hx)
      obtain ⟨x,hx⟩ := not_forall.mp he
      exact prod_eq_zero (mem_univ x) (ite_eq_right hx)) (by
      intro f
      exact (prod_eq_one fun x _ => ite_eq_left (show (e f x).1 = x.1 from rfl)).symm)
  rw [permanent,←h,sum_const,card_univ,Fintype.card_fun,Fintype.card_perm,hc]
  norm_num [Nat.factorial]

theorem pairs_row (hc : Fintype.card C = 2) {p : ℕ} (hp : 0 < p) :
    (∏ x, ∑ y, ‖pairs I C x y‖^p) = (pairs I C).permanent.re^2 := by
  have h (x : I × C) : (∑ y, ‖pairs I C x y‖^p) = 2 := by
    rw [Fintype.sum_prod_type,sum_eq_single x.1]
    · simp [pairs,hc]
    · intro i _ hi
      simp [pairs,Ne.symm hi,zero_pow hp.ne']
    · simp
  simp only [h,prod_const,card_univ,Fintype.card_prod,hc,pow_mul,pairs_per I C hc]
  norm_cast

def shifts (G : Type) [Group G] : G →* Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' g h := by ext x; exact mul_assoc g h x

theorem shifts_apply {G : Type} [Group G] (g x : G) : shifts G g x = g*x := rfl

theorem shifts_trans (G : Type) [Group G] : Transitive (shifts G) := by
  intro i j
  exact ⟨j*i⁻¹,by rw [shifts_apply,inv_mul_cancel_right]⟩

theorem shifts_base (G : Type) [Group G] :
    Determines (fun g i => shifts G g i) {1} := by
  intro g h he
  exact mul_right_cancel (b:=(1:G)) (he 1 (mem_singleton_self _))

variable [Group I] [Group C]
omit [DecidableEq C] in
theorem pairs_abs (hc : Fintype.card C = 2) :
    absSum (pairs I C) (shifts (I × C)) = 2 := by
  rw [absSum,Fintype.sum_prod_type,sum_eq_single (1:I)]
  · simp [shifts_apply,pairs,hc]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    apply prod_eq_zero (mem_univ (1 : I × C))
    simp [shifts_apply,pairs,hi]
  · simp

end Bases
