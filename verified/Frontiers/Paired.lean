import Frontiers.Lift

noncomputable section
namespace Four
open Finset Stars
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def pairCoeff (f : Signs E → Signs E → ℝ) (s t : Finset E) :=
  av fun x => av fun y => f x y * (chi s x * chi t y)

lemma pairInverse (f : Signs E → Signs E → ℝ) (x y : Signs E) :
    (∑ p : Finset E × Finset E, pairCoeff f p.1 p.2 * (chi p.1 x * chi p.2 y)) = f x y := by
  have h (s t) : pairCoeff f s t = coeff (fun z => coeff (f z) t) s := by
    unfold pairCoeff coeff; apply Stars.cong;intro z
    rw [← av_rmul]; apply Stars.cong;intro;ring
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [h,← mul_assoc,← sum_mul,inverse]

def signal (t : V → Signs E) (p : V → Finset E × Finset E) (x y : Signs E) :=
  ∏ i, chi (p i).1 (cross (t i) x y) * chi (p i).2 (cross (t i) y x)

omit [DecidableEq V] in
lemma signal_nn (t : V → Signs E) (p : V → Finset E × Finset E) :
    0 ≤ av fun x => av (signal t p x) := by
  have cr (a x y u w : Signs E) : cross a (shift u x) (shift w y) =
      shift (cross a u w) (cross a x y) := by
    funext j; cases h : a j <;> simp [cross,blend,shift,h]
  have h (u w x y : Signs E) :
      signal t p (shift u x) (shift w y) = signal t p u w * signal t p x y := by
    unfold signal;rw [← prod_mul_distrib]
    apply prod_congr rfl;intro i _
    rw [cr,cr,chi_shift,chi_shift];ring
  let m := av fun x => av (signal t p x)
  have a (u w : Signs E) : m = signal t p u w * m := by
    let g (x : Signs E) := av (signal t p x)
    change av g = _ * av g
    conv_lhs => rw [← av_shift u g]
    rw [← av_mul]
    apply Stars.cong;intro x
    unfold g;rw [← av_shift w (signal t p (shift u x)),← av_mul]
    exact Stars.cong fun y => h _ _ _ _
  have z (u : Signs E) := Stars.cong (a u)
  have e := Stars.cong z
  simp only [av_const,av_rmul] at e
  change m = m*m at e
  exact (mul_self_nonneg m).trans_eq e.symm

def crossed (t : V → Signs E) (f : V → Signs E → Signs E → ℝ) :=
  av fun x => av fun y => ∏ i, f i (cross (t i) x y) (cross (t i) y x)

lemma pairExpansion (t : V → Signs E) (f : V → Signs E → Signs E → ℝ) :
    crossed t f =
      ∑ p : V → Finset E × Finset E,
        (∏ i, pairCoeff (f i) (p i).1 (p i).2) * av (fun x => av (signal t p x)) := by
  have a (x y : Signs E) : (∏ i, f i (cross (t i) x y) (cross (t i) y x)) =
      ∑ p : V → Finset E × Finset E,
        (∏ i, pairCoeff (f i) (p i).1 (p i).2) * signal t p x y := by
    have z := Fintype.prod_sum (κ:=fun _ : V => Finset E × Finset E)
      (fun i p => pairCoeff (f i) p.1 p.2 *
       (chi p.1 (cross (t i) x y) * chi p.2 (cross (t i) y x)))
    simp only [pairInverse,prod_mul_distrib] at z
    simpa only [signal,prod_mul_distrib] using z
  unfold crossed
  simp_rw [a,av_sum,av_mul]

theorem comparePairs (t : V → Signs E) (f g : V → Signs E → Signs E → ℝ)
    (b : ∀ i s u, |pairCoeff (f i) s u| ≤ pairCoeff (g i) s u) :
    crossed t f ≤ crossed t g := by
  rw [pairExpansion,pairExpansion]
  apply sum_le_sum;intro p _
  apply mul_le_mul_of_nonneg_right _ (signal_nn t p)
  apply (le_abs_self _).trans
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => b i _ _)

lemma factorCoeff (s u v : Finset E) (hu : u ⊆ s) (hv : v ⊆ s)
    (f : E → Bool → Bool → ℝ) :
    pairCoeff (fun x y => ∏ i ∈ s, f i (x i) (y i)) u v =
      ∏ i ∈ s, av (fun x => av fun y => f i x y *
        ((if i ∈ u then sgn x else 1) * (if i ∈ v then sgn y else 1))) := by
  have a (x y : Signs E) : (∏ i ∈ s, f i (x i) (y i)) * (chi u x * chi v y) =
      ∏ i ∈ s, f i (x i) (y i) *
        ((if i ∈ u then sgn (x i) else 1) * (if i ∈ v then sgn (y i) else 1)) := by
    rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter]
    rw [show s.filter (· ∈ u) = u from by ext i;simp;exact fun h => hu h,
        show s.filter (· ∈ v) = v from by ext i;simp;exact fun h => hv h]
    rfl
  unfold pairCoeff;simp_rw [a]
  let k (i : E) (x y : Bool) := f i x y *
        ((if i ∈ u then sgn x else 1) * (if i ∈ v then sgn y else 1))
  have m (x : Signs E) := av_sub s (fun i => k i (x i))
  change av (fun x : Signs E => av (fun y : Signs E => ∏ i ∈ s, k i (x i) (y i))) = _
  simp_rw [m]
  exact av_sub s (fun i x => av (k i x))
end Four
