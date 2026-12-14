import Frontiers.Moment
import Frontiers.Growth
/-! Sharp upper bound on the actual number of admissible edge colorings. -/
noncomputable section
namespace Four
open Finset Stars
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Host V E) (s : Finset E)

def reads (i : V) := if (G.nb s i).card = 4 then insert i (G.nb s i) else G.nb s i

omit [Fintype E] [DecidableEq E] [Fintype V] in
lemma local_L (i j : V) (hn : j ∉ reads G s i) (x y : V → Label)
    (he : ∀ k, k ≠ i → x k = y k) : L (G.nb s j) j x = L (G.nb s j) j y := by
  have nb : i ∉ G.nb s j := by
    intro hit;apply hn;have h := G.neigh_symm _ _ _ hit
    unfold reads;split <;>simp [h]
  have v (w) : side (G.nb s j) x w = side (G.nb s j) y w := by
    apply prod_congr rfl;intro k hk
    rw [he k (by rintro rfl;contradiction)]
  rw [eval_L,eval_L,v,v]
  by_cases a : j = i
  · subst j
    have z : (G.nb s i).card ≠ 4 := by intro p;exact hn (by simp [reads,p])
    simp [evalSpin,bias,z]
  rw [he j a]

omit [Fintype E] [DecidableEq E] in
theorem product_bound (hd : ∀ i, (G.inc s i).card ≤ 5) :
    (av fun x => ∏ i, L (G.nb s i) i x)^5 ≤
      ∏ i, av (fun x => L (G.nb s i) i x^5) := by
  refine readFive _ (fun i => L_pos _ _) (reads G s) ?_ (local_L G s)
  intro i
  unfold reads;split
  · rename_i h;rw [card_insert_of_not_mem (loop _ _ _),h]
  rw [deg];exact hd _

def weight (d : ℕ) : ℝ := 2^d * A d / 4

omit [Fintype E] [DecidableEq E] in
lemma weighted (i : V) :
    weight (G.inc s i).card ^ 5 * (av fun x => L (G.nb s i) i x^5) =
    (num (G.inc s i).card : ℝ) / den (G.inc s i).card := by
  rw [fifth_moment _ _ (loop G s i),deg]
  unfold num den weight A
  push_cast;ring

lemma num_bound (d : ℕ) (h : d ≤ 5) :
    (num d : ℝ) / den d ≤ 384080 := by
  have p : 0 < (den d : ℝ) := by unfold den;positivity
  rw [div_le_iff₀ p]
  have m : num d ≤ 384080 * den d := by
    by_cases e : d = 5
    · rw [e,sharp]
    have a := strict
    simp only [rg,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq] at a
    exact (a d (by omega)).le
  exact_mod_cast m

lemma before_fifth (hd : ∀ i, (G.inc s i).card ≤ 5) :
    G.mass4 s ^ 2 ≤ (∏ i, weight (G.inc s i).card) * av (fun x => ∏ i, L (G.nb s i) i x) := by
  have z := (G.cover4 s hd).trans (major_bound G s hd)
  rw [transfer] at z
  have u : (∏ i, weight (G.inc s i).card) =
      (2:ℝ)^s.card * 2^s.card * (∏ i, A (G.inc s i).card)/4^Fintype.card V := by
    simp only [weight,prod_div_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
      hand, prod_const,card_univ]
    rw [mul_comm 2,pow_mul,sq]
  rw [u,div_mul_eq_mul_div,le_div_iff₀ (by positivity),Host.mass4,mul_pow]
  have b := mul_le_mul_of_nonneg_left z (sq_nonneg ((2:ℝ)^s.card))
  convert b using 1 <;> ring

theorem subset_bound (hd : ∀ i, (G.inc s i).card ≤ 5) :
    G.mass4 s ^ 10 ≤ ∏ i, (num (G.inc s i).card : ℝ) / den (G.inc s i).card := by
  have p : 0 ≤ (∏ i, weight (G.inc s i).card)^5 := by
    apply pow_nonneg;apply prod_nonneg;intro i _;unfold weight A;positivity
  rw [show 10 = 2*5 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (before_fifth G s hd) 5).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (product_bound G s hd) p).trans_eq ?_
  rw [← prod_pow,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => weighted G s i)

theorem sharp_upper : Palette.count Bool 3 G ^ 10 ≤ 384080 ^ Fintype.card V := by
  obtain ⟨t,_,hd,h⟩ := G.reduce4 univ
  rw [G.mass_univ4,G.count4_eq] at h
  have z := (pow_le_pow_left₀ (by positivity) h 10).trans (subset_bound G t hd)
  have b := z.trans (prod_le_prod (fun i _ => by positivity) (fun i _ => num_bound _ (hd i)))
  rw [prod_const,card_univ] at b
  exact_mod_cast b

theorem extremal_upper (n : ℕ) : Palette.M Bool 3 n ^ 10 ≤ 384080 ^ n := by
  obtain ⟨W,T,a,b,c,d,A,rfl,h⟩ := Palette.maximum Bool 3 n
  rw [← h]
  exact sharp_upper A
end Four
