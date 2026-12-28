module
public import R.Witness

@[expose] public section
noncomputable section
namespace Ratios
open Matrix Real Finset
variable {n d : ℕ}

def unitK (i j : Fin n) : Ker (Fin n) := fun a b => if i = a ∧ j = b then 1 else 0

def coeff (A : Ker (Fin n) →ₗ[ℝ] ℝ) (i j : Fin n) := A (unitK i j) + A (unitK j i)

theorem expandK (A : Ker (Fin n) →ₗ[ℝ] ℝ) (x : Ker (Fin n)) :
    A x = ∑ i, ∑ j, A (unitK i j) * x i j := by
  have he : (∑ i, ∑ j, x i j • unitK i j) = x := by
    funext a b
    simp [Finset.sum_apply,unitK,ite_and]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem upper (A : Ker (Fin n) →ₗ[ℝ] ℝ) (x : Ker (Fin n))
    (hx : ∀ i, x i i = 0) (hs : ∀ i j, x i j = x j i) :
    (∑ i, ∑ j ∈ univ.filter (i < ·), coeff A i j * x i j) = A x := by
  simp only [coeff,add_mul,sum_add_distrib,sum_filter]
  rw [sum_comm (f := fun i j => if i < j then A (unitK j i) * x i j else 0),
    ← sum_add_distrib,expandK]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt.mpr h.le]
  · subst j; simp [hx]
  · simp [h,not_lt.mpr h.le,hs j i]

def ratio (a : Ker (Fin n)) (P : Mat (Fin n)) : ℝ :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), (P i j) ^ (a i j)

theorem product_eq (A : Ker (Fin n) →ₗ[ℝ] ℝ) {P : Mat (Fin n)} (hp : Normalized P) :
    ratio (coeff A) P = exp (A (fun i j => log (P i j))) := by
  rw [← upper A _ (fun i => by rw [hp.2.1,log_one]) (fun i j => by rw [hp.sym i j])]
  simp only [ratio,exp_sum]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by
    rw [rpow_def_of_pos (hp.1 i j), mul_comm]

def off (n : ℕ) : Ker (Fin n) := fun i j => if i=j then 0 else 1

theorem coeff_sum (A : Ker (Fin n) →ₗ[ℝ] ℝ) :
    (∑ i, ∑ j ∈ univ.filter (i < ·), coeff A i j) = A (off n) := by
  rw [← upper A _ (by simp [off]) (fun i j => by simp [off,eq_comm])]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by
    simp [off,(mem_filter.mp hj).2.ne]

def root (e : Point d ≃ Fin n) : Ker (Fin n) →ₗ[ℝ] Ker (Site d) where
  toFun x i j := x (e (some i)) (e none) + x (e (some j)) (e none) - x (e (some i)) (e (some j))
  map_add' f g := by funext i j; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext i j; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem root_off (e : Point d ≃ Fin n) : root e (off n) = standard d := by
  funext i j
  change off n _ _ + off n _ _ - off n _ _ = _
  by_cases h : i=j <;> simp [off,standard,h]

def form (e : Point d ≃ Fin n) (r : ℝ) : Ker (Fin n) →ₗ[ℝ] ℝ :=
  (cost d r)⁻¹ • ((Φ d r).comp (root e))

theorem form_sum (e : Point d ≃ Fin n) {r : ℝ} (hc : 0 < cost d r) :
    (∑ i, ∑ j ∈ univ.filter (i < ·), coeff (form e r) i j) = -1 := by
  rw [coeff_sum,form,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,root_off]
  rw [show Φ d r (standard d) = -cost d r by simp [cost],mul_neg,inv_mul_cancel₀ hc.ne']

theorem form_prod (e : Point d ≃ Fin n) (r : ℝ) {P : Mat (Fin n)} (hp : Normalized P) :
    ratio (coeff (form e r)) P =
    exp ((cost d r)⁻¹ * Φ d r (rootLog (P.submatrix e e))) := by
  rw [product_eq _ hp]; rfl
