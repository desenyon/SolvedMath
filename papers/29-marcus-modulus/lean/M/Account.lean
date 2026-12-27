module
public import M.Slacks

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Real

def credit (m a : ℝ) : ℝ :=
  if 3/20 ≤ a then max 0 (if m ≤ 2/5 then lo m a else hi m a) else 0

theorem credit_nn (m a : ℝ) : 0 ≤ credit m a := by
  unfold credit; split
  · exact le_max_left _ _
  · exact le_rfl

theorem active {m a : ℝ} (h : credit m a ≠ 0) : 3/20 ≤ a := by
  by_contra he
  exact h (by simp [credit,he])

namespace Law.Regular
variable {I : Type} [Fintype I] [LinearOrder I]
variable {L : Law I} (R : L.Regular) (j : I → I) (diff : ∀ i, i ≠ j i)

def rowFor (L : Law I) (j : I → I) (i : I) :=
  if L.moved i ≤ 2/5 then j i else i

def pastFor (L : Law I) (j : I → I) (i : I) :=
  if credit (L.moved i) (L.excess i (j i)) = 0 then rowFor L j i
  else if L.moved i ≤ 2/5 then i else j i

theorem trigger {i : I} (h : pastFor L j i ≠ rowFor L j i) :
    3/20 ≤ L.excess i (j i) := by
  apply active (m:=L.moved i)
  intro e
  exact h (by simp [pastFor,e])

include R diff

theorem compatible (a b : I) (ne : a ≠ b) (h : rowFor L j a = rowFor L j b)
    (ha : pastFor L j a ≠ rowFor L j a) (hb : pastFor L j b ≠ rowFor L j b) :
    j a = j b ∧ pastFor L j a ≠ pastFor L j b := by
  have aa := trigger j ha
  have ab := trigger j hb
  have ea : credit (L.moved a) (L.excess a (j a)) ≠ 0 := fun e => ha (by simp [pastFor,e])
  have eb : credit (L.moved b) (L.excess b (j b)) ≠ 0 := fun e => hb (by simp [pastFor,e])
  unfold rowFor at h
  by_cases ma : L.moved a ≤ 2/5 <;> by_cases mb : L.moved b ≤ 2/5
  · simp only [ma,mb,ite_true] at h
    exact ⟨h,by simp [pastFor,ea,eb,ma,mb,ne]⟩
  · simp only [ma,mb,ite_true,ite_false] at h
    subst b
    exact False.elim ((R.conflict (diff a) (diff _) ma aa).not_ge ab)
  · simp only [ma,mb,ite_true,ite_false] at h
    subst a
    exact False.elim ((R.conflict (diff b) (diff _) mb ab).not_ge aa)
  · simp [ma,mb,ne] at h

def strategy (R : L.Regular) (j : I → I) (diff : ∀ i, i ≠ j i) : Plan I where
  row := rowFor L j
  prev := pastFor L j
  key := j
  compatible := R.compatible j diff

theorem receives (i : I) :
    credit (L.moved i) (L.excess i (j i)) ≤
      L.bonus ((R.strategy j diff).row i) ((R.strategy j diff).prev i) (j i) i := by
  by_cases h : credit (L.moved i) (L.excess i (j i)) = 0
  · simp only [strategy,pastFor,h,ite_true,L.inactive,le_refl]
  have hc := lt_of_le_of_ne (credit_nn _ _) (Ne.symm h)
  simp only [strategy,pastFor,h,ite_false]
  have hu := active h
  by_cases hm : L.moved i ≤ 2/5
  · simp only [rowFor,credit,hu,hm,ite_true] at hc ⊢
    rw [max_eq_right (by exact (lt_of_not_ge (fun hn => hc.ne (max_eq_left hn).symm)).le : 0 ≤ lo (L.moved i) (L.excess i (j i)))]
    exact R.low (diff i)
  · simp only [rowFor,credit,hu,hm,ite_true,ite_false] at hc ⊢
    rw [max_eq_right (by exact (lt_of_not_ge (fun hn => hc.ne (max_eq_left hn).symm)).le : 0 ≤ hi (L.moved i) (L.excess i (j i)))]
    exact R.high (diff i) (le_of_not_ge hm)

theorem corrected :
    ∑ i, ((∑ k, xl (L.p i k)) - exposure (L.p i) + credit (L.moved i) (L.excess i (j i))) ≤
      L.avg (fun σ => log (L.w σ)) := by
  apply le_trans _ (L.entropy (R.strategy j diff).bets)
  rw [sum_add_distrib,sum_add_distrib,(R.strategy j diff).aggregate]
  exact add_le_add le_rfl (sum_le_sum fun i _ => R.receives j diff i)

end Law.Regular
end Modulus
