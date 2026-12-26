module
public import AF.Evaluate
public import AF.Upper

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Function Sum
variable {I : Type} [Fintype I] [DecidableEq I]

theorem disc_columns (U : Sq I) :
    disc (fun i => proj (U.col i)) = U.det * Uᴴ.det := by
  rw [disc,det_conjTranspose,det_apply',star_sum]
  rw [mul_comm,Finset.sum_mul]
  apply sum_congr rfl
  intro τ _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [proj,vecMulVec_apply,Pi.star_apply,prod_mul_distrib,star_mul,star_prod,
    star_intCast,signR,Matrix.col,Matrix.transpose_apply]
  ring

theorem disc_expand (B : I → I → Sq I) :
    disc (fun i => ∑ j, B i j) = ∑ g : I → I, disc (fun i => B i (g i)) := by
  simp only [disc,Matrix.sum_apply,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum (κ:=fun _ : I => I) (fun i j => B i j (σ i) (τ i)),
    Finset.mul_sum,Finset.mul_sum]

abbrev Key (I : Type) := (I × I) ⊕ (I × I)
def block (W : I → Sq I) (a : I → I → ℝ) (i j : I) :=
  (a i j:ℂ) • proj ((W i).col j)

def pencilAt (W : I → Sq I) (a : I → I → ℝ) (z : Key I → ℂ) :=
  ∑ i, ∑ j, z (inl (i,j)) • block W a i j

def mark (g : I → I) := univ.filter fun p : I × I => p.2 = g p.1

def partner (z : Key I → ℂ) := ∏ i : I, ∑ j, ∏ l ∈ univ.erase j, z (inr (i,l))

def targetPoly (W : I → Sq I) (a : I → I → ℝ) : Joint (I × I) :=
  fun z => (pencilAt W a z).det * partner z

theorem mark_prod (g : I → I) (v : I × I → ℂ) :
    ∏ p ∈ mark g, v p = ∏ i, v (i,g i) := by
  simp [mark,prod_filter,Fintype.prod_prod_type]

theorem other_prod (g : I → I) (z : Key I → ℂ) :
    ∏ i, ∏ l ∈ univ.erase (g i), z (inr (i,l)) =
      ∏ p ∈ (mark g)ᶜ, z (inr p) := by
  rw [show (mark g)ᶜ = univ.filter (fun p => p.2 ≠ g p.1) by ext; simp [mark],
    prod_filter,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  congr 1
  ext j; simp

theorem partner_sum (z : Key I → ℂ) :
    partner z = ∑ g : I → I, ∏ p ∈ (mark g)ᶜ, z (inr p) := by
  rw [partner,Fintype.prod_sum (κ:=fun _ : I => I)
    (fun i j => ∏ l ∈ univ.erase j, z (inr (i,l)))]
  exact sum_congr rfl fun g _ => other_prod g z

theorem selected (W : I → Sq I) (a : I → I → ℝ) (g : I → I) (z : Key I → ℂ)
    (hz : ∀ p ∉ mark g, z (inl p)=0) :
    (pencilAt W a z).det =
      disc (fun i => block W a i (g i)) * ∏ p ∈ mark g, z (inl p) := by
  let U : Sq I := Matrix.of fun r i => W i r (g i)
  have hc (i) : U.col i = (W i).col (g i) := rfl
  have he : pencilAt W a z = rep U (fun i => z (inl (i,g i))*a i (g i)) := by
    rw [pencilAt,rep_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (g i),hc,block,smul_smul]
    · intro j _ hj
      rw [hz (i,j) (by simpa [mark]),zero_smul]
    simp
  rw [he,rep,det_mul,det_mul,det_diagonal,prod_mul_distrib,mark_prod]
  simp only [block,← hc]
  rw [disc_scale,disc_columns]
  ring

theorem extract (W : I → Sq I) (a : I → I → ℝ) (z : Key I → ℂ) :
    contract univ.toList (targetPoly W a) z = disc (fun i => herm (W i) (a i)) := by
  have he : targetPoly W a = fun z => ∑ g : I → I,
      (pencilAt W a z).det * ∏ i ∈ (mark g)ᶜ, z (inr i) := by
    funext z
    rw [targetPoly,partner_sum,Finset.mul_sum]
  have hr : (fun i => herm (W i) (a i)) = fun i => ∑ j, block W a i j := by
    funext i; exact rep_sum _ _
  rw [he,hr,disc_expand,contraction_sum
    (fun (g : I → I) z => (pencilAt W a z).det * ∏ i ∈ (mark g)ᶜ, z (inr i))]
  exact sum_congr rfl fun g _ =>
    contraction_eval (f:=fun z => (pencilAt W a z).det) (mark g) _ (selected W a g) z
