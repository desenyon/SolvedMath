import Many.Interaction

noncomputable section
namespace Many
open Real Finset Stars
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {k : ℕ}
variable (G : Host V E) (K l : ℝ) (u : V → ℝ)

def surcharge (k : ℕ) (l K : ℝ) := (R k * exp l)^2/K

lemma addition (S : Finset E) (e : E) (he : e ∉ S) (hK : 0 < K)
    (hl : l ≤ 0) (hu : ∀ i, u i ≤ 1)
    (low : surcharge k l K ≤ 1/2) (cap : ∀ i, ((G.inc (insert e S) i).card:ℝ)*k ≤ K) :
    Z G K l u k (insert e S) ≤ exp (2*surcharge k l K) * Z G K l u k S := by
  let Y := insert e S
  let w := weight G K l u Y (k:=k)
  let a := G.a e
  let b := G.b e
  let B := R k * exp l
  have bp : 0 ≤ B := by unfold B R;positivity
  have a1 := moment G K l u Y hK hl hu cap a (fun x => z x b) (fun x => zpos x b)
    (fun x => by simp [z,a,b,(G.loopless e).symm])
  have a2 := moment G K l u Y hK hl hu cap b (fun _ => 1) (by simp) (by simp)
  simp only [one_mul] at a2
  have t : (∑ x : Config V k, z x a * (z x b * w x)) ≤ B^2 * Z G K l u k Y :=
    (a1.trans (mul_le_mul_of_nonneg_left a2 bp)).trans_eq (by unfold B Z;ring)
  have y : Z G K l u k Y - Z G K l u k S ≤ surcharge k l K * Z G K l u k Y := by
    refine le_trans (b:=(∑ x : Config V k, z x a * (z x b * w x))/K) ?_
      ((div_le_div_of_nonneg_right t hK.le).trans_eq (by unfold surcharge B;ring))
    rw [Z,Z,← sum_sub_distrib,sum_div]
    refine sum_le_sum fun x _ => ?_
    have v : weight G K l u S x = exp (-bond G K x e) * w x := by
      unfold w weight energy Y
      rw [sum_insert he,← exp_add];congr 1;ring
    rw [v]
    change w x - _ ≤ _
    have r := mul_le_mul_of_nonneg_right (add_one_le_exp (-bond G K x e))
      (show 0 ≤ w x from (exp_pos _).le)
    change w x - _ ≤ _
    rw [show z x a * (z x b * w x) / K = bond G K x e * w x by unfold bond a b;ring]
    linarith only [r]
  have small : 0 ≤ surcharge k l K := div_nonneg (sq_nonneg _) hK.le
  have limit : surcharge k l K ≤ 1/2 → Z G K l u k Y ≤ exp (2*surcharge k l K) * Z G K l u k S := by
    intro hs
    have p : 0 ≤ Z G K l u k Y := sum_nonneg (fun _ _ => (exp_pos _).le)
    have q : 0 ≤ Z G K l u k S := sum_nonneg (fun _ _ => (exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) q)
    nlinarith [mul_le_mul_of_nonneg_left y small,
      mul_nonneg (show 0 ≤ surcharge k l K - 2*surcharge k l K ^2 by nlinarith) p]
  exact limit low


lemma increments (S : Finset E) (hK : 0 < K)
    (hl : l ≤ 0) (hu : ∀ i, u i ≤ 1)
    (low : surcharge k l K ≤ 1/2) (cap : ∀ i, ((G.inc S i).card:ℝ)*k ≤ K) :
    Z G K l u k S ≤ exp (2*S.card*surcharge k l K) * Z G K l u k ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have cap' (i : V) : ((G.inc S i).card:ℝ)*k ≤ K :=
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (G.sub_inc (subset_insert e S) i)))
        (Nat.cast_nonneg k)).trans (cap i)
    refine (addition G K l u S e he hK hl hu low cap).trans
      ((mul_le_mul_of_nonneg_left (ih cap') (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← exp_add,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
    congr 2;ring

def tailCost (k : ℕ) := ((k:ℝ)+1)*exp k

lemma site (k : ℕ) (t : ℝ) (hl : l ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ a : Fin (k+1), exp ((a.val:ℝ)*(l+t))) ≤
    exp (exp l + exp 1 * exp l * t + tailCost k * (exp l)^2) := by
  have e : exp (l+t) ≤ exp l + exp 1 * exp l * t := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at a
    rw [exp_add]
    have z := mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht') ht
    nlinarith [mul_le_mul_of_nonneg_left z (exp_pos l).le,
      mul_le_mul_of_nonneg_left a (exp_pos l).le]
  have bound (a : Fin (k+1)) : exp ((a.val:ℝ)*(l+t)) ≤
      (if a=0 then 1 else 0) + (if a.val=1 then exp (l+t) else 0) + exp k * (exp l)^2 := by
    by_cases z : a = 0
    · subst a;simp;positivity
    by_cases o : a.val=1
    · simp [z,o];positivity
    simp only [ite_eq_right z,ite_eq_right o,zero_add,sq,← exp_add,exp_le_exp]
    have m : 2 ≤ (a.val:ℝ) := by
      have w : a.val ≠ 0 := fun h => z (Fin.ext h)
      exact_mod_cast (by omega : 2 ≤ a.val)
    have u : (a.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    nlinarith
  have one : (∑ a : Fin (k+1), if a.val=1 then exp (l+t) else 0) ≤ exp (l+t) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have b : (univ.filter (fun a : Fin (k+1) => a.val=1)).card ≤ 1 :=
      card_le_one.mpr (fun _ h _ q => Fin.ext ((mem_filter.mp h).2.trans (mem_filter.mp q).2.symm))
    exact mul_le_of_le_one_left (exp_pos _).le (by exact_mod_cast b)
  refine (sum_le_sum (s:=univ) (fun a _ => bound a)).trans (le_trans ?_ (add_one_le_exp _))
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold tailCost
  linarith only [one,e]

def err (k : ℕ) (w : ℝ) := w + (tailCost k + R k ^2)*w^2

lemma partition (S : Finset E) (hK : 1 ≤ K)
    (hl : l ≤ 0) (hu : ∀ i, u i ≤ 1) (hp : ∀ i, 0 ≤ u i)
    (small : (R k * exp l)^2 ≤ 1/2) (cap : ∀ i, ((G.inc S i).card:ℝ)*k ≤ K)
    (size : 2*(S.card:ℝ) ≤ Fintype.card V*K) :
    Z G K l u k S ≤ exp (Fintype.card V * err k (exp l) + exp 1 * exp l * ∑ i, u i) := by
  have kp : 0 < K := by linarith
  have low : surcharge k l K ≤ 1/2 :=
    (div_le_self (sq_nonneg _) hK).trans small
  have base : Z G K l u k ∅ ≤
      exp (∑ i, (exp l + exp 1 * exp l * u i + tailCost k * (exp l)^2)) := by
    let m (i : V) (a : Fin (k+1)) := exp ((a.val:ℝ)*(l+u i))
    have e : Z G K l u k ∅ = ∏ i, ∑ a, m i a := by
      rw [Fintype.prod_sum (κ:=fun _ : V => Fin (k+1)) m]
      simp [Z,weight,energy,z,m,Real.exp_sum]
    rw [e,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      (fun i _ => site l k (u i) hl (hp i) (hu i))
  refine (increments G K l u S kp hl hu low cap).trans
    ((mul_le_mul_of_nonneg_left base (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  have c : 2*S.card*surcharge k l K ≤ Fintype.card V * (R k * exp l)^2 := by
    rw [surcharge,← mul_div_assoc,div_le_iff₀ kp]
    exact (mul_le_mul_of_nonneg_right size (sq_nonneg _)).trans_eq (by ring)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_sum]
  unfold err
  linarith only [c]
end Many
