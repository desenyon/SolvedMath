import Frontiers.Words
/-! Sum disjoint histograms indexed by multisets of missing colors. -/
noncomputable section
namespace Cube
open Finset Nat
variable {C : Type} [Fintype C] [DecidableEq C] {s : ℕ}

def missing (z : Sym C s) (c : C) := Multiset.count c (z:Multiset C)
def profile (k : ℕ) (z : Sym C s) (c : C) := k - missing z c
omit [Fintype C] in
lemma missing_le (z : Sym C s) (c : C) : missing z c ≤ s :=
  (Multiset.count_le_card c z.val).trans z.property.le
lemma missing_sum (z : Sym C s) : ∑ c, missing z c = s :=
  (Multiset.sum_count_eq_card (m:=z.val) (fun i _ => mem_univ i)).trans z.property

variable (C : Type) [Fintype C] [DecidableEq C] {k d : ℕ}
theorem word_bound (hs : s ≤ k) (he : k * Fintype.card C = d+s) :
    (Fintype.card C+s-1).choose s * (d ! * (k-s)^s) ≤ W C k d * (k !)^Fintype.card C := by
  let T (z : Sym C s) := words (profile k z) d
  have l (z : Sym C s) (c) : missing z c ≤ k := (missing_le _ _).trans hs
  have a (z : Sym C s) : (∑ c, profile k z c) = d := by
    have b (c : C) : profile k z c + missing z c = k := Nat.sub_add_cancel (l z c)
    have t := sum_congr (s₁:=univ) rfl (fun c _ => b c)
    rw [sum_add_distrib,missing_sum,sum_const,Finset.card_univ,smul_eq_mul,mul_comm,he] at t
    omega
  have e (z : Sym C s) : fac (profile k z) * (k-s)^s ≤ (k !)^Fintype.card C := by
    conv_lhs => rhs;rw [← missing_sum z,← prod_pow_eq_pow_sum]
    rw [fac,← prod_mul_distrib,← Finset.card_univ,← prod_const]
    apply prod_le_prod (by intros;omega)
    intro c _
    rw [missing_sum]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show k-s ≤ k+1-missing z c by
      have := missing_le z c;omega) _).trans
      (Nat.pow_sub_le_descFactorial k _))).trans_eq (Nat.factorial_mul_descFactorial (l z c))
  have b (z : Sym C s) : d ! * (k-s)^s ≤ (T z).card * (k !)^Fintype.card C := by
    refine (Nat.mul_le_mul_right _ (factorial_words d _ (a z))).trans ?_
    rw [mul_assoc];exact Nat.mul_le_mul_left _ (e z)
  have m : ∑ z, (T z).card ≤ W C k d := by
    have p : (↑(univ : Finset (Sym C s)) : Set (Sym C s)).PairwiseDisjoint T := by
      intro z _ y _ ne;apply disjoint_left.mpr;intro x hx hy
      apply ne;apply Subtype.ext;apply Multiset.ext.mpr;intro c
      have h := congrFun ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) c
      change k - missing z c = k - missing y c at h
      change missing z c = missing y c
      have := l z c;have := l y c;omega
    rw [← card_biUnion p]
    apply card_le_card;intro x hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    rw [(mem_filter.mp hz).2];intro c;exact Nat.sub_le _ _
  have u := sum_le_sum (s:=univ) (fun z _ => b z)
  rw [sum_const,Finset.card_univ,Sym.card_sym_eq_choose,smul_eq_mul,← sum_mul] at u
  exact u.trans (Nat.mul_le_mul_right _ m)

theorem bulk (hs : s ≤ k) (he : k * Fintype.card C = d+s) :
    (Fintype.card C+s-1).choose s * ((k*Fintype.card C)! * (k-s)^s) ≤
    W C k d * (k !)^Fintype.card C * (k * Fintype.card C)^s := by
  have h : (k*Fintype.card C)! ≤ d ! * (k * Fintype.card C)^s := by
    have z := Nat.factorial_mul_descFactorial (show s ≤ k*Fintype.card C by omega)
    rw [show k*Fintype.card C-s = d by omega] at z
    exact z.symm.le.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  apply le_trans _ (Nat.mul_le_mul_right _ (word_bound C hs he))
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans_eq (by ring)
end Cube
