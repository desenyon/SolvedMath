import Many.Stirling
import Many.Cube
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination

/- Adapted from the graph library of SolvedMath, commit f21b989. See SOURCES.md. -/
/-! Distinct missing colors. This works for small k even when s exceeds k. -/
noncomputable section
namespace Cube
open Finset Palette
open scoped Nat
variable (C : Type) [Fintype C] [DecidableEq C] {k d s : ℕ}

theorem distinct_words (hk : 0 < k) (he : k * Fintype.card C = d+s) :
    (Fintype.card C).choose s * (d ! * k^s) ≤ W C k d * (k !)^Fintype.card C := by
  let P := (univ : Finset C).powersetCard s
  let f (S : Finset C) (c : C) := if c ∈ S then k-1 else k
  let T (S : Finset C) := words (f S) d
  have r (S) (hS : S ∈ P) : S.card = s := (mem_powersetCard.mp hS).2
  have a (S) (hS : S ∈ P) : (∑ c, f S c) = d := by
    have b (c : C) : f S c + (if c ∈ S then 1 else 0) = k := by unfold f;split <;> omega
    have t := sum_congr (s₁:=univ) rfl (fun c _ => b c)
    simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,r S hS,Nat.cast_id,
      sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card C),he] at t
    omega
  have e (S) (hS : S ∈ P) : fac (f S) * k^s = (k !)^Fintype.card C := by
    have u : k^s = ∏ c, if c ∈ S then k else 1 := by rw [← prod_filter];simp [r S hS]
    rw [fac,u,← prod_mul_distrib,← card_univ,← prod_const]
    apply prod_congr rfl;intro c _
    unfold f;split
    · rw [mul_comm];simpa [Nat.sub_add_cancel hk] using (Nat.factorial_succ (k-1)).symm
    simp
  have b (S) (hS : S ∈ P) : d ! * k^s ≤ (T S).card * (k !)^Fintype.card C := by
    refine (Nat.mul_le_mul_right _ (factorial_words d _ (a S hS))).trans ?_
    rw [mul_assoc,e S hS]
  have m : ∑ S ∈ P, (T S).card ≤ W C k d := by
    have p : (P:Set (Finset C)).PairwiseDisjoint T := by
      intro z _ y _ ne;apply disjoint_left.mpr;intro x hx hy
      apply ne;ext c
      have h := congrFun ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) c
      change f z c = f y c at h
      by_cases l : c ∈ z <;> by_cases u : c ∈ y <;> simp [f,l,u] at h ⊢ <;> omega
    rw [← card_biUnion p]
    apply card_le_card;intro x hx
    obtain ⟨S,_,hz⟩ := mem_biUnion.mp hx
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [(mem_filter.mp hz).2];intro c;unfold f;split <;> omega
  have u := sum_le_sum b
  rw [sum_const,smul_eq_mul,← sum_mul,show P.card = (Fintype.card C).choose s by
    simp [P]] at u
  exact u.trans (Nat.mul_le_mul_right _ m)

def distinctTerm (q s : ℕ) := (q.choose s:ℝ) / (√(q:ℝ))^s
lemma divide_distinct {q : ℕ} (hq : 0 < q) (he : k*q = d+s)
    (w : ℝ) (b : (q.choose s:ℝ) * ((d !:ℝ) * (k:ℝ)^s) ≤ w * (k !:ℝ)^q) :
    distinctTerm q s * center q k ≤ w / (√(q:ℝ))^d := by
  have h : ((k*q)!:ℝ) ≤ (d !:ℝ) * ((k:ℝ)*q)^s := by
    have z := Nat.factorial_mul_descFactorial (show s ≤ k*q by omega)
    rw [show k*q-s = d by omega] at z
    exact_mod_cast z.symm.le.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  let r := √(q:ℝ)
  have t : r^(k*q) * r^s = r^d * (q:ℝ)^s := by
    rw [he,pow_add,mul_assoc,← pow_add,← two_mul,pow_mul]
    rw [show r^2 = (q:ℝ) by unfold r;rw [Real.sq_sqrt (by positivity)]]
  rw [distinctTerm,center,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at h
  calc
    _ ≤ (q.choose s:ℝ) * ((d !:ℝ)*((k:ℝ)^s*(q:ℝ)^s))* r^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by unfold r;positivity)
    _ = ((q.choose s:ℝ) * ((d !:ℝ) * (k:ℝ)^s)) * ((q:ℝ)^s * r^d) := by ring
    _ ≤ w * (k !:ℝ)^q * ((q:ℝ)^s * r^d) :=
      mul_le_mul_of_nonneg_right b (by unfold r;positivity)
    _ = w * (r^s * ((k !:ℝ)^q * r^(k*q))) := by
      linear_combination -w*(k !:ℝ)^q * t

theorem distinct_lower [Nonempty C] (hk : 0 < k) (hs : s ≤ Fintype.card C) :
    distinctTerm (Fintype.card C) s * center (Fintype.card C) k ≤ B C k := by
  let q := Fintype.card C
  let d := k*q-s
  have e : k*q = d+s := (Nat.sub_add_cancel (hs.trans (Nat.le_mul_of_pos_left _ hk))).symm
  refine le_trans (divide_distinct Fintype.card_pos e _ ?_) (common_lower C k d)
  exact_mod_cast distinct_words C hk e
end Cube
/-! A lower bound for growing palettes. The loss is logarithmic in the palette
size and independent of the cap. -/
noncomputable section
namespace Cube
open Real Palette Stirling
open scoped Nat

lemma choose_scale {s q : ℕ} (hq : 0 < q) (hs : s ≤ q) :
    (√(q:ℝ))^s / (s !:ℝ) * (((q:ℝ)-s)/q)^s ≤ distinctTerm q s := by
  have a : ((q:ℝ)-s)^s ≤ (s !:ℝ) * (q.choose s:ℝ) := by
    rw [← Nat.cast_sub hs]
    exact_mod_cast ((Nat.pow_le_pow_left (show q-s ≤ q+1-s by omega) s).trans
      (Nat.pow_sub_le_descFactorial q s)).trans_eq (Nat.descFactorial_eq_factorial_mul_choose q s)
  rw [distinctTerm,div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have z : (√(q:ℝ))^s * (√(q:ℝ))^s = (q:ℝ)^s := by
    rw [← mul_pow,← sq,sq_sqrt (by positivity)]
  calc
    _ = ((q:ℝ)-s)^s * (q:ℝ)^s := by rw [← z];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (q:ℝ)^s)).trans_eq (by ring)

def logLoss (q : ℕ) := 4 + log (√π) + 1/2 * log (2*(q:ℝ))

lemma sqrt_gain {q : ℕ} (hq : 4 ≤ q) :
    √(q:ℝ) - logLoss q ≤ log (distinctTerm q (Nat.sqrt q)) := by
  let s := Nat.sqrt q
  have h : 2 ≤ s := Nat.le_sqrt.mpr hq
  have hs : s ≤ q := Nat.sqrt_le_self q
  have sq : s*s ≤ q := Nat.sqrt_le q
  have a : 2*s ≤ q := (Nat.mul_le_mul_right s h).trans sq
  have p : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have u : 1 ≤ (s:ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have v : 0 < (s:ℝ) := by linarith
  have f : 0 < (q:ℝ)-s := by rw [sub_pos];exact_mod_cast (by omega : s < q)
  have w : (s:ℝ)^2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  have rr : √(q:ℝ) < s+1 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' q
  have t := choose_scale (by omega : 0 < q) hs
  refine le_trans ?_ (log_le_log (by positivity) t)
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),log_pow]
  have r := (show (s:ℝ) ≤ √(q:ℝ) from Real.le_sqrt_of_sq_le w)
  have b := mul_le_mul_of_nonneg_left (log_le_log v r) v.le
  have c := retained (by omega : 0 < q) a
  have e : -2 ≤ -2*(s:ℝ)^2/q := by rw [le_div_iff₀ p];linarith
  have g := (stirling_error (by omega : 0 < s)).2
  rw [log_stirlingSeq_formula,log_div v.ne' (exp_pos _).ne',log_exp] at g
  have l : 1/(s:ℝ) ≤ 1 := (div_le_one v).mpr u
  have m : log (2*(s:ℝ)) ≤ log (2*(q:ℝ)) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num))
  unfold logLoss
  linarith only [rr,b,c,e,g,l,m]

theorem many_lower (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] {k : ℕ}
    (hq : 4 ≤ Fintype.card C) (hk : 0 < k) :
    let q := Fintype.card C
    log (center q k) + √(q:ℝ) - logLoss q ≤ log (B C k) := by
  let q := Fintype.card C
  have a : 0 < distinctTerm q (Nat.sqrt q) := by
    have b := Nat.choose_pos (Nat.sqrt_le_self q)
    have p : 0 < q := by unfold q;omega
    unfold distinctTerm;positivity
  have h := log_le_log (mul_pos a (center_pos Fintype.card_pos))
    (distinct_lower C hk (Nat.sqrt_le_self q))
  rw [log_mul a.ne' (center_pos Fintype.card_pos).ne'] at h
  dsimp only
  unfold q at h
  linarith only [h,sqrt_gain hq]
end Cube
