module
public import S.Arc

@[expose] public section
noncomputable section
namespace Four
open MvPolynomial Matrix Finset
open scoped Kronecker

abbrev Copies (k : ℕ) := Fin 4 → Fin (k+1)
abbrev Axes := Option (Fin 4)
def rows (q : ℝ) (i : Fin 4) : Axes → ℝ
  | none => q
  | some j => if j=i then 1 else 0

def family (k : ℕ) (q : ℝ) (i : Fin 4 × Fin k) := rows q i.1

theorem paired_simplex (k : ℕ) :
    paired (family k (-1/4)) (family k 1) = (3/4:ℝ) • (simplex ⊗ₖ ones k) := by
  ext i j
  simp [paired,family,Fintype.sum_option,rows,ones,kroneckerMap_apply,simplex]
  split_ifs <;> first | norm_num;done | grind

def idx (k : ℕ) (i : Fin 4) (j : Fin (k+1)) : Axes →₀ ℕ :=
  Finsupp.single none j.val + Finsupp.single (some i) (k-j.val)
def idxs (k : ℕ) (z : Copies k) := ∑ i, idx k i (z i)
def tot (k : ℕ) (z : Copies k) := ∑ i, (z i).val
def mag (k : ℕ) (q : ℝ) (j : Fin (k+1)) := q^j.val * bin k j.val
def mags (k : ℕ) (q : ℝ) (z : Copies k) := ∏ i, mag k q (z i)

theorem lf_rows (q : ℝ) (i : Fin 4) :
    lf (rows q i) = C q * X none + X (some i) := by
  simp [lf,rows,Fintype.sum_option,X,C_mul_monomial,apply_ite (monomial _)]

theorem lf_power (k : ℕ) (q : ℝ) (i : Fin 4) :
    lf (rows q i) ^ k = ∑ j, monomial (idx k i j) (mag k q j) := by
  rw [lf_rows,add_pow,Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,←map_pow,X_pow_eq_monomial,X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
      ←map_natCast (C (σ:=Axes) (R:=ℝ)),mul_comm,C_mul_monomial]
  simp [idx,mag,bin,mul_comm]

theorem lf_all (k : ℕ) (q : ℝ) :
    ∏ i, lf (family k q i) = ∑ z, monomial (idxs k z) (mags k q z) := by
  rw [Fintype.prod_prod_type]
  simp only [family,prod_const,card_univ,Fintype.card_fin,lf_power]
  rw [Fintype.prod_sum (κ:=fun _ => Fin (k+1))]
  exact sum_congr rfl fun z _ => prod_mono _ (fun i => idx k i (z i)) (fun i => mag k q (z i))

theorem idxs_some (k : ℕ) (z : Copies k) (i : Fin 4) :
    idxs k z (some i) = k-(z i).val := by
  simp [idxs,idx,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [sum_eq_single i] <;> simp_all

theorem idxs_inj (k : ℕ) : Function.Injective (idxs k) := by
  intro z w h
  funext i
  have hh := DFunLike.congr_fun h (some i)
  rw [idxs_some,idxs_some] at hh
  exact Fin.ext (by omega)

theorem idxs_weight (k : ℕ) (z : Copies k) :
    weight (idxs k z) = fac (tot k z) * ∏ i, fac (k-(z i).val) := by
  have h : idxs k z none = tot k z := by
    simp [idxs,idx,Finsupp.finsetSum_apply,tot]
  simp only [weight,Fintype.prod_option,h,idxs_some,fac]

end Four
