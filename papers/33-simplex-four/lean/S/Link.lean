module
public import S.Angle
@[expose] public section
noncomputable section
namespace Four
open Finset
open scoped ComplexConjugate

def circlePt (x : ℝ) := (1+ang x)/2
@[fun_prop] theorem cpt_ct : Continuous circlePt := by unfold circlePt; fun_prop

theorem proj_bin (n k : ℕ) (hk : k ≤ n) (a b : ℂ) :
    ave (fun x => (a*ang x+b)^n * conj (ang x)^k) =
    (a^k*b^(n-k)*n.choose k : ℂ) := by
  let g := fun i x => (a^i*b^(n-i)*n.choose i)*(ang x^i * conj (ang x)^k)
  have e (x : ℝ) : (a*ang x+b)^n * conj (ang x)^k = ∑ i ∈ range (n+1), g i x := by
    rw [add_pow,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    ring
  simp_rw [e]
  rw [ave_sum _ g (by intros; unfold g; fun_prop)]
  simp only [g, ave_mul,ave_orth,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,
    ite_eq_left (Nat.lt_succ_of_le hk)]

theorem link_avg (i j : ℕ) :
    ave (fun x => (circlePt x ^ 2)^i * conj (circlePt x ^ 2)^j) = (link i j : ℂ) := by
  have hz (x : ℝ) : conj (circlePt x) = circlePt x * conj (ang x) := by
    simp only [circlePt,map_div₀,map_add,map_one,map_ofNat,div_mul_eq_mul_div,
      add_mul,ang_mul,one_mul,add_comm]
  have e (x : ℝ) : (circlePt x ^ 2)^i * conj (circlePt x ^ 2)^j =
      ((1/2:ℂ)*ang x+1/2)^(2*(i+j))*conj (ang x)^(2*j) := by
    rw [map_pow,hz,←pow_mul,←pow_mul,mul_pow,←mul_assoc,←pow_add,
      show 2*i+2*j=2*(i+j) by omega,show circlePt x=(1/2:ℂ)*ang x+1/2 by unfold circlePt;ring]
  simp_rw [e]
  rw [proj_bin _ _ (by omega),←pow_add,show 2*j+(2*(i+j)-2*j)=2*(i+j) by omega,
    pow_mul,show ((1/2:ℂ)^2)=1/4 by norm_num,div_pow,one_pow]
  unfold link bin
  rw [←Nat.choose_symm (show 2*i ≤ 2*(i+j) by omega),show 2*(i+j)-2*i=2*j by omega]
  push_cast
  ring

def pairPoly (k : ℕ) (z : ℂ) := ∑ i ∈ range (k+1), (splitWt k i : ℂ) * z^i

theorem vals_avg (k : ℕ) :
    (vals k : ℂ) = ave (fun x =>
      pairPoly k (circlePt x^2) * pairPoly k (conj (circlePt x^2))) := by
  let s := range (k+1)
  let g := fun i j x => (splitWt k i * splitWt k j : ℂ) *
      ((circlePt x ^ 2)^i * conj (circlePt x ^ 2)^j)
  have hg (i j) : Continuous (g i j) := by unfold g; fun_prop
  have hp (x) : pairPoly k (circlePt x^2) * pairPoly k (conj (circlePt x^2)) =
      ∑ i ∈ s, ∑ j ∈ s, g i j x := by
    unfold pairPoly
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold g;ring
  simp_rw [hp]
  rw [ave_sum s (fun i x => ∑ j ∈ s, g i j x) (fun i _ => continuous_finsetSum s fun j _ => hg i j)]
  unfold vals
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [ave_sum s (g i) (fun j _ => hg i j)]
  exact sum_congr rfl fun j _ => by simp only [g,ave_mul,link_avg]

end Four
