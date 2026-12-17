import Discount

/-! A strict total separation and quantitative local bounds. The
comparison is symmetric after reversing the orientation and swapping
the two weight systems. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}
  {p q : V → ℤ} {a : ℤ}

omit [Nonempty V] in
theorem Levels.reverse (h : Levels r p q a) : Levels (rev r) q p a :=
  ⟨h.pos,h.right,h.left,h.incoming,h.out,h.same.symm⟩

omit [Nonempty V] in
theorem Levels.symmetric (h : Levels r p q a) : dist q p = dist p q := by
  have e (u : V) : rise q p u = rise p q u + (p u - q u) := by unfold rise;omega
  unfold dist
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,h.same,sub_self,add_zero]

variable (h : Levels r p q a) (hr : IsOriented r) (ht : ¬HasTriangle r)
include h hr ht

theorem Levels.weak_gap : a ≤ dist p q := by
  obtain ⟨v,hv⟩ := (ordinary hr ht p (fun i => (h.left i).le)).witness hr
  have := (gap_nonneg hr v v p q).trans (h.estimate hr v v)
  omega

variable (f : Reflects r)
include f

theorem Levels.local_bound (j : V) (hp : ∀ v, dist p q - a < p v) :
    rise p q j ≤ (((Triangle.incoming r j).card : ℤ)+1) * (dist p q-a) := by
  let n := ((Triangle.incoming r j).card : ℤ)+1
  have ni : 0 < (Triangle.incoming r j).card := f.reverse.feasible.out j
  have n₂ : 2 ≤ n := by unfold n;omega
  have hn : 0 < n := by omega
  let s := dist p q - a
  have hs : 0 ≤ s := sub_nonneg.mpr (h.weak_gap hr ht)
  let b := n*s+1
  have hb : 0 < b := by have := mul_nonneg hn.le hs;unfold b;omega
  have hle (v) : b ≤ n*p v := by
    have h₁ := mul_le_mul_of_nonneg_left (show s+1 ≤ p v by have := hp v;unfold s;omega) hn.le
    rw [mul_add,mul_one] at h₁
    unfold b
    omega
  by_contra! bad
  change n*s < rise p q j at bad
  have hd : b ≤ rise p q j := by unfold b;omega
  obtain ⟨v,hv⟩ := discount_witness hr ht p j n b hb.le hle
  have low := h.estimate hr j v
  change _ ≤ 3 * (score r v p - (a - dist p q)) at low
  by_cases e : r j v
  · have g := (gap_nonneg hr j v p q).trans low
    have u := mul_le_mul_of_nonneg_left (show -s ≤ score r v p by unfold s;omega) hn.le
    rw [mul_neg] at u
    have k := hv.trans (mul_le_mul_of_nonneg_left (discount_out hr ht f e) hb.le)
    rw [mul_neg_one] at k
    unfold b at k
    omega
  by_cases eq : j = v
  · subst v
    rw [discount_self hr,mul_zero] at hv
    have non := le_of_mul_le_mul_left (hv.trans_eq (mul_zero n).symm) hn
    simp only [price,missed.mpr (hr.loopless _),ite_true] at low
    have t := mul_le_mul_of_nonneg_right n₂ hs
    unfold b at hd
    unfold rise at low bad hd
    unfold s at *
    omega
  simp only [price,missed.mpr e,ite_eq_right eq] at low
  have g := mul_le_mul_of_nonneg_left (show b-s ≤ score r v p by unfold s;omega) hn.le
  have t := discount_le r j v
  have c : discount r j v ≤ n-1 := by unfold n;omega
  have k := g.trans (hv.trans (mul_le_mul_of_nonneg_left c hb.le))
  rw [mul_sub n b s,mul_sub b n 1,mul_one,mul_comm b n] at k
  unfold b at k
  omega

theorem Levels.separated : a < dist p q := by
  by_contra! hn
  have he := (h.weak_gap hr ht).antisymm hn
  have zero (i) : rise p q i = 0 := by
    have k := h.local_bound hr ht f i (by rw [he,sub_self];exact h.left)
    rw [he,sub_self,mul_zero] at k
    exact le_antisymm k (le_max_left _ _)
  have t := h.pos
  rw [he] at t
  simp [dist,zero] at t

end
end Triangle.Strict
