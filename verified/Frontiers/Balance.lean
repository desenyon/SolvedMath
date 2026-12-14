import Frontiers.Incidence
import Mathlib.Data.Finset.Powerset
/-! The Fourier coefficients of a local balance constraint. -/
noncomputable section
namespace Ice
open Finset Stars Four
variable {E : Type} [DecidableEq E] [Fintype E]

def ones (s : Finset E) (x : E → Bool) := (s.filter fun e => x e = true).card
def bal (s : Finset E) (x : E → Bool) : ℝ := if 2*ones s x = s.card then 1 else 0

lemma layer (s : Finset E) (j : ℕ) :
    av (fun x : E → Bool => if ones s x = j then (1:ℝ) else 0) =
    (s.card.choose j : ℝ) / 2^s.card := by
  let f (t : Finset E) (i : E) (b : Bool) : ℝ := if b = decide (i ∈ t) then 1 else 0
  have a (t : Finset E) (ht : t ∈ s.powersetCard j) (x : E → Bool) :
      (∏ i ∈ s, f t i (x i)) = if t = s.filter (fun e => x e = true) then 1 else 0 := by
    simp only [f,prod_boole]
    split
    · rename_i h
      symm;apply if_pos
      ext i
      by_cases hi : i ∈ s
      · simp [hi,h i hi]
      · have no : i ∉ t := fun it => hi ((mem_powersetCard.mp ht).1 it)
        simp [hi,no]
    · rename_i h
      symm;apply if_neg
      rintro rfl;exact h (by intro i hi; simp [hi])
  have b (x : E → Bool) :
      (if ones s x = j then (1:ℝ) else 0) =
        ∑ t ∈ s.powersetCard j, ∏ i ∈ s, f t i (x i) := by
    rw [sum_congr rfl (fun t h => a t h x)]
    simp [ones,mem_powersetCard,filter_subset]
  have u (t : Finset E) (i : E) : av (f t i) = 1/2 := by
    by_cases h : i ∈ t <;> norm_num [av_bool,f,h]
  simp_rw [b,av_sum,av_sub s (f _),u]
  simp [card_powersetCard,div_eq_mul_inv]

lemma bal_av (s : Finset E) (he : s.card % 2 = 0) :
    av (bal s) = (s.card.choose (s.card/2) : ℝ)/2^s.card := by
  rw [← layer s]
  apply Stars.cong;intro x
  unfold bal;apply if_congr _ rfl rfl;omega

lemma outside_bal (s t : Finset E) (h : ¬t ⊆ s) : coeff (bal s) t = 0 := by
  obtain ⟨e,he,hn⟩ := not_subset.mp h
  apply outside _ _ he
  intro x
  have q : s.filter (fun j => flip e x j = true) = s.filter (fun j => x j = true) := by
    apply filter_congr;intro j hj
    have n : j ≠ e := by rintro rfl;contradiction
    simp [Stars.flip,shift,n]
  simp only [bal,ones,q]

lemma odd_bal (s t : Finset E) (h : t.card % 2 ≠ 0) : coeff (bal s) t = 0 := by
  have m (x : E → Bool) : bal s (shift (fun _ => true) x) = bal s x := by
    have e := Host.split_card s x
    simp only [bal,ones,shift,Bool.true_xor,Bool.not_eq_true]
    simp only [show ∀ b : Bool, ((!b) = true) = (b = false) by intro b;cases b <;> decide]
    split <;> split <;> first | rfl | omega
  have a := shifted (bal s) t (fun _ => true)
  have b : Odd t.card := Nat.odd_iff.mpr (by omega)
  simp only [m,chi,sgn,if_true,prod_const,b.neg_one_pow] at a
  linarith

omit [DecidableEq E] [Fintype E] in
lemma total (s : Finset E) (x : E → Bool) : bal s x * ∑ e ∈ s, sgn (x e) = 0 := by
  have a : (∑ e ∈ s, sgn (x e)) = (s.card : ℝ) - 2*(ones s x : ℝ) := by
    have m (e) : sgn (x e) = 1 - 2*(if x e then (1:ℝ) else 0) := by
      cases h : x e <;> norm_num [sgn]
    simp only [m,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,ones]
  rw [a]
  unfold bal;split
  · rename_i h
    rw [← h];push_cast;ring
  · simp

lemma symmetric (s t : Finset E) (e j : E) (he : e ∈ s) (hj : j ∈ s)
    (ne : e ∉ t) (nj : j ∉ t) :
    coeff (bal s) (insert j t) = coeff (bal s) (insert e t) := by
  let σ := Equiv.swap j e
  let p := Equiv.arrowCongr σ (Equiv.refl Bool)
  have eq (x : E → Bool) (i : E) : p x i = x (Equiv.swap j e i) := by
    simp [p,σ]
  have m (i : E) : Equiv.swap j e i ∈ s ↔ i ∈ s := by
    by_cases h : i=j
    · simp [h,he,hj]
    by_cases l : i=e
    · simp [l,he,hj]
    rw [Equiv.swap_apply_of_ne_of_ne h l]
  have inv (x : E → Bool) : bal s (p x) = bal s x := by
    have q : ones s (p x) = ones s x := by
      refine card_bij (fun i _ => Equiv.swap j e i) (by simp [eq,m]) (fun _ _ _ _ h => σ.injective h) ?_
      intro i hi
      exact ⟨Equiv.swap j e i,by simpa [eq,m] using hi,by simp⟩
    rw [bal,bal,q]
  have b (x : E → Bool) : chi (insert j t) (p x) = chi (insert e t) x := by
    unfold chi;rw [prod_insert nj,prod_insert ne,eq,Equiv.swap_apply_left]
    congr 1
    apply prod_congr rfl; intro i hi
    rw [eq,Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)]
  unfold coeff av
  rw [← Equiv.sum_comp p (fun x => bal s x * chi (insert j t) x)]
  simp_rw [inv,b]

lemma step (s t : Finset E) (e : E) (he : e ∈ s) (hn : e ∉ t) (sub : t ⊆ s) :
    ((s \ t).card : ℝ) * coeff (bal s) (insert e t) +
    (∑ j ∈ t, coeff (bal s) (t.erase j)) = 0 := by
  let k (j : E) := av (fun x => bal s x * chi t x * sgn (x j))
  have nz : (∑ j ∈ s, k j) = 0 := by
    unfold k
    rw [← av_sum]
    have q (x : E → Bool) : (∑ j ∈ s, bal s x * chi t x * sgn (x j)) = 0 := by
      rw [← mul_sum,mul_right_comm,total,zero_mul]
    simp_rw [q,av_const]
  have a (j) (hj : j ∈ t) : k j = coeff (bal s) (t.erase j) := by
    unfold k coeff
    apply Stars.cong;intro x
    have p : chi t x = sgn (x j) * chi (t.erase j) x := (mul_prod_erase t (fun i => sgn (x i)) hj).symm
    rw [p]
    cases h : x j <;> simp [sgn]
  have b (j) (hj : j ∈ s \ t) : k j = coeff (bal s) (insert e t) := by
    obtain ⟨u,v⟩ := mem_sdiff.mp hj
    rw [← symmetric s t e j he u hn v]
    unfold k coeff
    apply Stars.cong;intro x
    rw [chi,chi,prod_insert v];ring
  rw [← sum_sdiff sub, sum_congr rfl b, sum_congr (s₁:=t) rfl a,sum_const,nsmul_eq_mul] at nz
  exact nz

theorem signs (s t : Finset E) : 0 ≤ (-1:ℝ)^(t.card/2) * coeff (bal s) t := by
  induction t using Finset.strongInductionOn
  rename_i t ih
  by_cases sub : t ⊆ s
  · by_cases z : t = ∅
    · simp only [z,card_empty,Nat.zero_div,pow_zero,one_mul,coeff]
      apply av_nn; intro x; simp [chi,bal];split <;> norm_num
    by_cases odd : t.card % 2 ≠ 0
    · rw [odd_bal s t odd,mul_zero]
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr z
    let u := t.erase e
    have n : u.card + 1 = t.card := card_erase_add_one he
    have q := step s u e (sub he) (not_mem_erase e t) ((erase_subset e t).trans sub)
    rw [show insert e u = t from insert_erase he] at q
    have p : 0 < ((s \ u).card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨e,mem_sdiff.mpr ⟨sub he,not_mem_erase e t⟩⟩ : 0 < (s \ u).card)
    have k : 0 ≤ -((-1:ℝ)^(t.card/2)) * (∑ j ∈ u, coeff (bal s) (u.erase j)) := by
      rw [mul_sum]
      apply sum_nonneg;intro j hj
      have c := card_erase_add_one hj
      have a : u.erase j ⊂ t := (erase_ssubset hj).trans (erase_ssubset he)
      have r : t.card/2 = (u.erase j).card/2 + 1 := by omega
      rw [r,pow_succ,mul_neg_one,neg_neg]
      exact ih _ a
    apply nonneg_of_mul_nonneg_right _ p
    rw [mul_left_comm, show ((s \ u).card : ℝ) * coeff (bal s) t =
        -(∑ j ∈ u, coeff (bal s) (u.erase j)) by linarith, mul_neg,← neg_mul]
    exact k
  · rw [outside_bal s t sub,mul_zero]
end Ice
