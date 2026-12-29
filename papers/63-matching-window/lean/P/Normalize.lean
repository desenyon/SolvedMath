module
public import P.Bank

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {D : Data} {p U P x M : ℝ} {n m : ℕ}
  {F : Type} [Field F] [Fintype F] {d : Fin n → Dist (Cell F)} {w : Fin n → ℝ}

theorem full_min (r : Ready D) (hi : size (Fin n) ≤ D.N)
    (v : 0 ≤ p) (u : p ≤ 1/2) (up : 0 ≤ U) (y : 2*U ≤ D.N)
    (g : (1-p)^m ≤ U/D.N) (h : ∀ i, Good p (w i) (d i)) :
    exp (-2*U) ≤ pr (table d (m+1)) full := by
  have a := r.Np
  have b := div_nonneg up a.le
  have c : U/D.N ≤ 1/2 := by rw [div_le_iff₀ a];linarith
  have t : exp (-2*(U/D.N)) ≤ 1-U/D.N := by
    rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*(U/D.N)))
      (show 0 ≤ 1-U/D.N by linarith),mul_le_mul_of_nonneg_left c b]
  rw [full_prod]
  calc
    exp (-2*U) ≤ ∏ _i : Fin n, exp (-2*(U/D.N)) := by
      rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,exp_le_exp]
      have j : (n:ℝ) ≤ D.N := by simpa [size] using hi
      field_simp
      linarith only [mul_le_mul_of_nonneg_right j up]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      intro i _
      exact t.trans (sub_le_sub_left ((solo_le (h i) (m+1) v (by linarith)).trans
        ((pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ m)).trans g)) _)

def extra (D : Data) (P : ℝ) := (2+P)/D.L
def tariff (U P : ℝ) := 6*U+2+17*U^2+4*U*(2+P)

theorem toll_le (r : Ready D) (v : 0 ≤ p) (u : p ≤ 1/2) (l : D.l = rate p)
    (hi : x ≤ D.N) (lo : D.N/2 ≤ x) (a : 0 ≤ M) (b : M ≤ D.N)
    (up : 0 ≤ U) (pp : 0 ≤ P) (g : (1-p)^m ≤ U/D.N) (y : noise D x ≤ U/D.N) :
    toll D x M p m (extra D P) ≤ tariff U P/D.N := by
  have np := r.Np
  have lp := r.Lp
  have w : 0 ≤ (1-p)^m := pow_nonneg (by linarith) _
  have A : (1-p)^m*(2*p)*M ≤ 4*U*D.L/D.N := by
    have i : p ≤ 2*D.l := by rw [l,rate];nlinarith
    calc
      _ ≤ U/D.N*(2*(2*D.l))*D.N := by have := r.lp;gcongr
      _ = _ := by rw [← r.eq];ring
  have B : 0 ≤ (1-p)^m*(2*p)*M := by positivity
  have sq : ((1-p)^m*(2*p)*M)^2 ≤ 16*U^2/D.N := by
    apply (pow_le_pow_left₀ B A 2).trans
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (L_sq r) (sq_nonneg U)]
  have j : x*((1-p)^m)^2 ≤ U^2/D.N := by
    apply (mul_le_mul hi (pow_le_pow_left₀ w g 2) (sq_nonneg _) np.le).trans
    field_simp
    exact le_rfl
  have e : extra D P*((1-p)^m*(2*p)*M) ≤ 4*U*(2+P)/D.N := by
    unfold extra
    apply (mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ (2+P)/D.L)).trans
    field_simp
    exact le_rfl
  have o : 1/x ≤ 2/D.N := by rw [div_le_div_iff₀ (by linarith) np];linarith
  unfold toll cost tariff
  simp only [div_eq_mul_inv] at g y o sq j e ⊢
  linarith only [o,g,y,sq,j,e]
