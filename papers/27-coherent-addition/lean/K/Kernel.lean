module
public import K.Classical
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
abbrev Hom (n : ℕ) := Sq n →ₗ[ℂ] Sq n

def R : Z 4 4 :=
  !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]

def coZ : Tensor ℤ 4 := fun a b i j => R i b * R j a
def az : Tensor ℤ 4 := fun a b i j => data a b i j + coZ a b i j
def gz : Tensor ℤ 4 := fun a b i j => 8 * data a b i j + 20 * coZ a b i j
def A : Hom 4 := core + flipped (cm R)
def G : Hom 4 := (8:ℂ) • core + (20:ℂ) • flipped (cm R)

theorem co_entry (a b i j : J) : coeff (flipped (cm R)) a b i j = (coZ a b i j : ℂ) := by
  change (cm R * (single a b (1:ℂ))ᵀ * (cm R)ᴴ) i j = _
  simp [transpose_single,sand_single,coZ]

theorem A_entry (a b i j : J) : coeff A a b i j = (az a b i j : ℂ) := by
  change coeff core a b i j + coeff (flipped (cm R)) a b i j = _
  rw [core_eq,co_entry,az,Int.cast_add]

theorem G_entry (a b i j : J) : coeff G a b i j = (gz a b i j : ℂ) := by
  change (8:ℂ) * coeff core a b i j + 20 * coeff (flipped (cm R)) a b i j = _
  rw [core_eq,co_entry,gz]
  push_cast
  rfl

theorem A_pos : Positive A := by
  intro X h
  exact (core_pos h).add (h.transpose.mul_mul_conjTranspose_same _)

theorem G_pos : Positive G := by
  intro X h
  exact ((core_pos h).smul (show (0:ℂ) ≤ 8 by norm_num)).add
    ((h.transpose.mul_mul_conjTranspose_same _).smul (show (0:ℂ) ≤ 20 by norm_num))

theorem A_value : gamma (coeff A) = 184 := by
  rw [show coeff A = _ from funext fun a => funext fun b => funext fun i => funext (A_entry a b i),
    evalT_eq,show evalT az = 184 by decide +kernel]
  norm_num

set_option maxHeartbeats 5000000 in
theorem adj_az : ∀ a b i j : J,
    evalT (n:=3) (fun x y r s => az (drop a x) (drop b y) (drop i r) (drop j s)) =
    pm a * pm b * pm i * pm j * gz a b i j := by decide +kernel

theorem adj_A (a b i j : J) :
    gamma (fun x y r s : I => coeff A (drop a x) (drop b y) (drop i r) (drop j s)) =
    (pm a:ℂ) * pm b * pm i * pm j * coeff G a b i j := by
  simp only [A_entry,G_entry]
  rw [evalT_eq,adj_az]
  push_cast
  rfl

theorem gm_three_A (U V : Rect 3 4) :
    gamma (coeff (compMap A U V)) = coeff (compMap G (dual U) (dual V)) 0 0 0 0 := by
  rw [gm_expand,comp_coef]
  simp only [bars_minor,adj_A]
  simp only [bars,transpose_apply,conjTranspose_apply,dual,of_apply,
    star_mul,star_intCast,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun a _ => ?_
  ring

theorem A_good : Hered A := by
  intro m U V
  by_cases h : 4 < m
  · rw [gm_excess _ _ _ h]
  interval_cases m
  · rw [gamma_zero]; norm_num
  · rw [gamma_step (n:=0)]
    simp [eps,gamma_zero]
    exact (pos_comp A_pos U V _ (psingle 0)).diag_nonneg
  · exact two (pos_comp A_pos U V)
  · rw [gm_three_A]
    exact (pos_comp G_pos _ _ _ (psingle 0)).diag_nonneg
  · rw [gm_comp,A_value]
    exact mul_nonneg (mul_star_self_nonneg _) (mul_nonneg (star_mul_self_nonneg _) (by norm_num))
end Shift
