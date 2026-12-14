import Frontiers.FixedLower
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
