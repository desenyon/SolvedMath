module
public import J.Product

@[expose] public section
noncomputable section
namespace Web
open Finset Real

theorem threshold : exp c = exp (8*G/π)/4 := by
  rw [c_eq,exp_sub,exp_log (by norm_num : (0:ℝ) < 4)]

def regular (p q r : ℕ) :=
  (∏ k ∈ range q, chord p r k) ^ ((p:ℝ)/(2*q*((r:ℝ)+1)))

theorem regular_lt {p q r : ℕ} (hp : p = q+2*r+1) (hq : 2 ≤ q) :
    regular p q r < exp (8*G/π)/4 := by
  have ha (k : ℕ) (hk : k ∈ range q) : 0 < chord p r k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have h : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
    let b : ℝ := n/(2*(p:ℝ))
    have he : 2*(p:ℝ)*b = n := by unfold b; field_simp
    have hm : b < 1/2 := by
      unfold b; rw [div_lt_iff₀ (by positivity)]
      linarith [show (n:ℝ) < p by exact_mod_cast (by omega : n < p)]
    exact (arc hp he hm hk).1
  have ht := poly_upper hp hq
  unfold polygon at ht
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [←threshold,regular,Real.rpow_def_of_pos (prod_pos ha),log_prod (fun k hk => (ha k hk).ne'),
    exp_lt_exp,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

theorem actual_gt (N : ℕ) :
    ∃ p q r : ℕ, N ≤ r ∧ N ≤ q ∧ 1 ≤ r ∧ 2 ≤ q ∧ p = q+2*r+1 ∧
      ∃ P : Mat (Ix p q), Lorentz P ∧ P.rank ≤ 3 ∧
        exp (8*G/π)/4 < quotient r P ^ (1 / ((q:ℝ)*((r:ℝ)+1))) := by
  obtain ⟨p,q,r,h1,h2,h3,h4,hp,P,hP,hR,h⟩ := family N
  refine ⟨p,q,r,h1,h2,h3,h4,hp,P,hP,hR,?_⟩
  obtain ⟨h0,hl⟩ := quotient_log hP r
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [←threshold,Real.rpow_def_of_pos h0,hl,exp_lt_exp,← mul_div_assoc,
    lt_div_iff₀ (by positivity)]
  linarith
