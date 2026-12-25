module
public import Range.Parity
@[expose] public section
noncomputable section
namespace SignRange
open Finset
variable {J R : Type*} [DecidableEq J] [CommRing R]
variable {x : J → R}

theorem block (hx : ∀ i, x i*x i=0) (s : Finset J) (hs : s.Nonempty) (z : R)
    (Q : R → Prop) (hq : ∀ a, Allowed x s z a → Makes Q 2 (a*a)) :
    ∃ a b, Makes Q (2^#s) a ∧ Makes Q (2^#s) b ∧
      (∏ i ∈ s, x i)*b=(∏ i ∈ s, x i)*z^(2^#s) ∧
      a-b=(factor #s:R)*(∏ i ∈ s, x i)*z^(2^#s-#s) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · have hp : 0 < #s := card_pos.mpr h
      have qa (a : R) (ha : Allowed x s (z+x i) a) : Makes Q 2 (a*a) := by
        apply hq
        apply allow_add hi z a true
        simpa [sign] using ha
      have qb (a : R) (ha : Allowed x s (z-x i) a) : Makes Q 2 (a*a) := by
        apply hq
        apply allow_add hi z a false
        simpa [sign,sub_eq_add_neg] using ha
      obtain ⟨a,b,ha,hb,eb,ea⟩ := ih h (z+x i) qa
      obtain ⟨c,d,hc,hd,ed,ec⟩ := ih h (z-x i) qb
      rw [card_insert_of_notMem hi,prod_insert hi,pow_succ,Nat.mul_two]
      refine ⟨a*d,b*c,ha.mul hd,hb.mul hc,?_,?_⟩
      · have h1 := squash z (x i) (hx i) (2^#s)
        have h2 := squash z (-x i) (by simp [hx i]) (2^#s)
        rw [← sub_eq_add_neg,neg_mul,neg_mul,neg_inj] at h2
        let v := ∏ j ∈ s, x j
        have ex : v*c=v*d := by
          rw [← sub_eq_zero,← mul_sub,ec]
          obtain ⟨t,ht⟩ := h
          have hv : v*v=0 := by
            conv_rhs => rw [← zero_mul (∏ j ∈ s.erase t, x j)]
            calc
              v*v = v*(x t*(∏ j ∈ s.erase t, x j)) := by rw [mul_prod_erase _ _ ht]
              _ = _ := by rw [← mul_assoc,vanish hx ht]
          rw [← mul_assoc,mul_left_comm v, hv,mul_zero,zero_mul]
        calc
          _ = x i * ((v*b)*c) := by unfold v; ring
          _ = x i * (z+x i)^(2^#s)*(v*c) := by rw [eb]; unfold v; ring
          _ = x i * (z-x i)^(2^#s)*v*z^(2^#s) := by rw [h1,ex,ed]; unfold v; ring
          _ = _ := by rw [h2,pow_add]; unfold v; ring
      · rw [factor_step _ hp,Int.cast_mul,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
          Int.cast_natCast,← Nat.two_mul]
        let v := ∏ j ∈ s, x j
        let C : R := factor #s
        let m := 2^#s
        let k := m-#s
        calc
          _ = (a-b)*d - b*(c-d) := by ring
          _ = C*((z+x i)^k*(v*d) - (v*b)*(z-x i)^k) := by
            rw [ea,ec]
            unfold C v k m
            ring
          _ = C*v*((z+x i)^k*(z-x i)^m - (z+x i)^m*(z-x i)^k) := by
            rw [ed,eb]; unfold v m; ring
          _ = _ := by
            rw [crossing z (x i) (hx i) m #s hp Nat.lt_two_pow_self]
            unfold C v m
            ring
    · rw [not_nonempty_iff_eq_empty.mp h] at hq ⊢
      simp only [insert_empty_eq,card_singleton,prod_singleton,pow_one]
      have hh (t : Bool) : Allowed x {i} z (z+(sign t:R)*x i) :=
        ⟨fun _ => t,by simp [signedSum]⟩
      have ha := hq _ (hh true)
      have hb := hq _ (hh false)
      simp only [sign,ite_true,Bool.false_eq_true,ite_false,Int.cast_one,Int.cast_neg,
        neg_mul,one_mul,← sub_eq_add_neg] at ha hb
      refine ⟨_,_,ha,hb,?_,?_⟩
      · rw [← sq,sub_eq_add_neg]
        have e := squash z (-x i) (by simp [hx i]) 2
        rwa [neg_mul,neg_mul,neg_inj] at e
      · norm_num [factor]
        ring

end SignRange
