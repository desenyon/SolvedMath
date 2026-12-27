module
public import M.Separate

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus Sum Equiv

variable {p : ℕ} {a : Bool} {t x z : ℝ}

theorem drop_edge (hp : Good p) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hw : weak false a x) (h : x ≤ z + √t) :
    wgt p false a x ≤ wgt p true a z / 2 + edge*t*x^4 := by
  have he := edge_pos
  have hy := tiny_pos
  have hb : 0 ≤ bump a := by cases a <;> norm_num [bump]
  refine (weak_est hp hx hw).trans ?_
  change 1*bump a*tiny*x^8 ≤ 512*bump a*tiny*z^8/2 + edge*t*x^4
  rcases le_total x (2*z) with u|u
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx u 8)
      (show 0 ≤ bump a * tiny by positivity)
    linarith only [h']
  apply le_add_of_nonneg_of_le (by positivity)
  have h' := pow_le_pow_left₀ hx (show x ≤ 2*√t by linarith) 2
  rw [mul_pow,sq_sqrt ht] at h'
  have h4 : x^4 ≤ 16*t := by nlinarith [pow_le_pow_left₀ (sq_nonneg x) h' 2]
  have hc : 16*bump a*tiny ≤ edge := by
    have hl := cutoff_pos
    cases a <;> norm_num [bump,tiny,edge] <;> field_simp <;> norm_num
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ bump a*tiny*x^4 by positivity)
  linarith only [h5,mul_le_mul_of_nonneg_right hc (show 0 ≤ t*x^4 by positivity)]

theorem drop_internal (hp : Good p) (lo : 99/100 ≤ x) (hi : x ≤ 1) :
    log (1+x^p) + (1-x)/4 ≤ log (1+x^2) := by
  have hx : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (1+x^p)/(1+x^2) by positivity)
  rw [log_div (by positivity) (by positivity)] at hl
  have h : (1+x^p)/(1+x^2) ≤ 1-(1-x)/4 := by
    rw [div_le_iff₀ (by positivity)]
    have a := pow_le_pow_of_le_one hx.le hi (show 3 ≤ p by have := hp.1;omega)
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 3*x^2-1 by nlinarith)]
  linarith

variable {D J : Type} [Fintype D] [Fintype J] [DecidableEq J]
variable {W : J → D → ℂ} {b : J → Bool}
def plain (_ : Bool) := false
def doubled (_ : Unit) := true

theorem price_left (hp : Good p) {u v : D → ℂ} (a : Bool)
    (h : overlap u v ≤ 1) (lo : 99/100 ≤ overlap u v)
    (z : D → ℂ) (E : Bool → J → ℝ) (hn : ∀ i j, 0 ≤ E i j)
    (hd : ∀ i j, wgt p false (b j) (overlap (two u v i) (W j)) ≤
      wgt p true (b j) (overlap z (W j)) / 2 + E i j) :
    price p (Sum.elim (two u v) W) (Sum.elim plain b) (inl a) + (1-overlap u v)/4 ≤
      log (1+overlap u v ^ 2) +
      log (1+mass p (Sum.elim (one z) W) (Sum.elim doubled b) (inl ())) + ∑ j, E a j := by
  let T := fun j => wgt p true (b j) (overlap z (W j))
  have ht : 0 ≤ ∑ j, T j := sum_nonneg fun _ _ => wgt_nonneg _ _ _ (nn _ _)
  have hs := sum_le_sum (s:=univ) fun j _ => hd a j
  rw [sum_add_distrib,←sum_div] at hs
  have e : mass p (two u v) plain a = overlap u v ^ p := by
    rw [mass,sum_erase_eq_sub (mem_univ a),Fintype.sum_bool]
    cases a <;> simp [two,wgt,plain,rev v u]
  have ez : mass p (one z) doubled () = 0 := by simp [mass]
  rw [price,splitL,e,splitL,ez,zero_add,elim_inl,show multi (plain a) = 1 from rfl,one_mul]
  have hq := nn u v
  have hw : 0 ≤ ∑ j, wgt p (plain a) (b j) (overlap (two u v a) (W j)) :=
    sum_nonneg fun _ _ => wgt_nonneg _ _ _ (nn _ _)
  have hh := cost_diff
    (show 0 < 1+(overlap u v ^ p + ∑ j, wgt p (plain a) (b j) (overlap (two u v a) (W j))) by positivity)
    (show 1 ≤ (1+overlap u v ^ p)*(1+∑ j,T j) by nlinarith [pow_nonneg hq p])
    (sum_nonneg (s:=univ) fun j _ => hn a j)
    (by unfold plain;unfold T at *;nlinarith [pow_nonneg hq p])
  rw [log_mul (by positivity) (by positivity)] at hh
  change _ ≤ _ + log (1+∑ j,T j) + _
  linarith only [hh,drop_internal hp lo h]

end Bases
