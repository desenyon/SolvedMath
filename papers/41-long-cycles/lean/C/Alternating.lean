module
public import C.Scale

@[expose] public section
noncomputable section
namespace LongCycles
open Finset Real
open scoped Fin.NatCast
variable {p : ℕ} [NeZero p] {z e : Fin p → ℝ}

theorem same_side (ho : Odd p) (z : Fin p → ℝ) :
    ∃ i, 0 ≤ z i * z (i+1) := by
  by_contra! hn
  have h : ∀ n : ℕ, 0 < (-1:ℝ)^n * z (n:Fin p) * z 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : z 0 ≠ 0 := by intro he; have := hn 0; rw [he,zero_mul] at this; linarith
      simpa [pow_two] using sq_pos_of_ne_zero h0
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      apply pos_of_mul_pos_left _ (sq_nonneg (z (n:Fin p)))
      linarith only [mul_neg_of_pos_of_neg ih (hn (n:Fin p))]
  have ht := h p
  rw [ho.neg_one_pow,Fin.natCast_self] at ht
  nlinarith [sq_nonneg (z 0)]

theorem traverse (ho : Odd p) (a b f : Fin p → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (ha : ∀ i, f i * a i ≤ b (i+1)) (hb : ∀ i, f i * b i ≤ a (i+1)) (k : Fin p) :
    (∏ i, f i) * a k ≤ b k := by
  have h (n : ℕ) : (∏ j ∈ range n, f (k+(j:Fin p))) * a k ≤
      (if Even n then a else b) (k+(n:Fin p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [prod_range_succ,Nat.cast_succ,← add_assoc,Nat.even_add_one]
      rw [mul_right_comm,mul_comm _ (f _)]
      refine (mul_le_mul_of_nonneg_left ih (hf _)).trans ?_
      by_cases he : Even n
      · simpa [he] using ha (k+(n:Fin p))
      · simpa [he] using hb (k+(n:Fin p))
  have ht := h p
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),Fin.natCast_self,add_zero,
    ← Fin.prod_univ_eq_prod_range (fun i => f (k+i))] at ht
  have hh : ∏ i, f (k+i) = ∏ i, f i := Equiv.prod_comp (Equiv.addLeft k) f
  simpa [hh] using ht

def weight (z : Fin p → ℝ) (i : Fin p) := 1 - z i ^ 2

def Tilt (e z : Fin p → ℝ) := ∀ (s : ℝ), |s| < 1 → ∀ i,
  (1-s^2)*e i ≤ (1-s*z i)*(1-s*z (i+1))

theorem telescope (ho : Odd p) (he : ∀ i, 0 ≤ e i) (hz : ∀ i, |z i| ≤ 1)
    (hc : Tilt e z) (k : Fin p) {t v : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (hv : 0 ≤ v) (hr : v*(1-t^2) = t^2) :
    (∏ i, e i)/den (weight z) v ≤ (1-t*|z k|)/(1+t*|z k|) := by
  obtain ⟨s,hs,hk⟩ : ∃ s : ℝ, |s| = t ∧ s*z k = t*|z k| := by
    rcases le_total 0 (z k) with h|h
    · exact ⟨t,abs_of_nonneg ht,by rw [abs_of_nonneg h]⟩
    · exact ⟨-t,by rw [abs_neg,abs_of_nonneg ht],by rw [abs_of_nonpos h]; ring⟩
  have hw (i) : 0 ≤ weight z i := by
    unfold weight
    nlinarith [sq_abs (z i),pow_le_pow_left₀ (abs_nonneg _) (hz i) 2]
  let f (i) := e i / (1+v*weight z i)
  have hf (i) : 0 ≤ f i := by have := hw i; exact div_nonneg (he i) (by positivity)
  have hg (r : ℝ) (hr' : |r| = t) (i : Fin p) :
      f i * (1+r*z i) ≤ 1-r*z (i+1) := by
    have hh := hc r (hr'.trans_lt hu) i
    have hd : r^2 = t^2 := by rw [← hr',sq_abs]
    have ha' : 0 < 1+r*z i := by
      have hh' : |r*z i| < 1 := by rw [abs_mul,hr']; exact (mul_le_of_le_one_right ht (hz i)).trans_lt hu
      linarith [(abs_lt.mp hh').1]
    have hm : (1+v*weight z i)*(1-t^2) = (1-r*z i)*(1+r*z i) := by
      unfold weight
      linarith only [hr,congrArg (fun a => a*z i^2) hr,congrArg (fun a => a*z i^2) hd]
    have := hw i
    unfold f; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by nlinarith : 0 < 1-t^2)
    rw [mul_assoc (1-r*z _),hm]
    rw [hd] at hh
    linarith only [mul_le_mul_of_nonneg_right hh ha'.le]
  have hl := traverse ho (fun i => 1+s*z i) (fun i => 1-s*z i) f hf
    (hg s hs) (fun i => by simpa [neg_mul,sub_eq_add_neg] using hg (-s) (by rw [abs_neg,hs]) i) k
  simp only [f,prod_div_distrib,hk] at hl
  exact (le_div_iff₀ (by positivity)).mpr hl
