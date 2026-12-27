module
public import L.Basic

@[expose] public section
noncomputable section
namespace Lag
open MvPolynomial Matrix Finset
open scoped Kronecker

variable (m : ℕ)

abbrev Copies (k : ℕ) := Fin m → Fin (k+1)
abbrev Axes := Option (Fin m)
def rows (q : ℝ) (i : Fin m) : (Axes m) → ℝ
  | none => q
  | some j => if j=i then 1 else 0

def family (k : ℕ) (q : ℝ) (i : Fin m × Fin k) := rows m q i.1

theorem paired_shift (k : ℕ) (q : ℝ) :
    paired (family m k q) (family m k 1) = shifted m 1 q ⊗ₖ ones k := by
  ext i j
  simp [paired,family,Fintype.sum_option,rows,ones,kroneckerMap_apply,shifted,Matrix.one_apply]
  split_ifs <;> simp_all [eq_comm,add_comm]

def idx (k : ℕ) (i : Fin m) (j : Fin (k+1)) : (Axes m) →₀ ℕ :=
  Finsupp.single none j.val + Finsupp.single (some i) (k-j.val)
def idxs (k : ℕ) (z : Copies m k) := ∑ i, idx m k i (z i)
def tot (k : ℕ) (z : Copies m k) := ∑ i, (z i).val
def mag (k : ℕ) (q : ℝ) (j : Fin (k+1)) := q^j.val * bin k j.val
def mags (k : ℕ) (q : ℝ) (z : Copies m k) := ∏ i, mag k q (z i)

theorem lf_rows (q : ℝ) (i : Fin m) :
    lf (rows m q i) = C q * X none + X (some i) := by
  simp [lf,rows,Fintype.sum_option,X,C_mul_monomial,apply_ite (monomial _)]

theorem lf_power (k : ℕ) (q : ℝ) (i : Fin m) :
    lf (rows m q i) ^ k = ∑ j, monomial (idx m k i j) (mag k q j) := by
  rw [lf_rows,add_pow,Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,←map_pow,X_pow_eq_monomial,X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
      ←map_natCast (C (σ:=(Axes m)) (R:=ℝ)),mul_comm,C_mul_monomial]
  simp [idx,mag,bin,mul_comm]

theorem lf_all (k : ℕ) (q : ℝ) :
    ∏ i, lf (family m k q i) = ∑ z, monomial (idxs m k z) (mags m k q z) := by
  rw [Fintype.prod_prod_type]
  simp only [family,prod_const,card_univ,Fintype.card_fin,lf_power]
  rw [Fintype.prod_sum (κ:=fun _ => Fin (k+1))]
  exact sum_congr rfl fun z _ => prod_mono _ (fun i => idx m k i (z i)) (fun i => mag k q (z i))

theorem idxs_some (k : ℕ) (z : Copies m k) (i : Fin m) :
    idxs m k z (some i) = k-(z i).val := by
  simp [idxs,idx,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [sum_eq_single i] <;> simp_all

theorem idxs_inj (k : ℕ) : Function.Injective (idxs m k) := by
  intro z w h
  funext i
  have hh := DFunLike.congr_fun h (some i)
  rw [idxs_some,idxs_some] at hh
  exact Fin.ext (by omega)

theorem idxs_weight (k : ℕ) (z : Copies m k) :
    weight (idxs m k z) = fac (tot m k z) * ∏ i, fac (k-(z i).val) := by
  have h : idxs m k z none = tot m k z := by
    simp [idxs,idx,Finsupp.finsetSum_apply,tot]
  simp only [weight,Fintype.prod_option,h,idxs_some,fac]

end Lag
