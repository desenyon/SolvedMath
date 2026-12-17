import Avoid

/-! A law on the smaller projection and a law on the rows avoiding x
combine in fixed proportions. The pair may be reused for all weights. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V} {p q : V → ℝ}

def mean (A : Finset V) (p f : V → ℝ) := ∑ y ∈ A, p y * f y

omit [DecidableEq V] in
theorem mean_bound {A : Finset V} {p f g : V → ℝ} {k t : ℝ}
    (pos : ∀ i, 0 ≤ p i) (norm : (∑ i ∈ A, p i) = 1)
    (h : ∀ i ∈ A, k + g i ≤ t * f i) :
    k + mean A p g ≤ t * mean A p f := by
  have e := sum_le_sum (s := A) fun i hi => mul_le_mul_of_nonneg_left (h i hi) (pos i)
  simp only [mul_add,sum_add_distrib,← sum_mul,norm,one_mul,mul_left_comm (p _) t,← mul_sum] at e
  exact e

def blendValue (r : X → Finset V) (x : V) (p q f : V → ℝ) :=
  f x + 2 * mean (ground (lowerRow r x)) q f + 4 * mean (kept r x) p f

theorem Rows.first_law (b : Rows r w)
    (t : Table (traceRow r (kept r x))) (c : Common (traceRow r (kept r x)) p)
    (hy : y ∈ kept r x) :
    3*size w + variation r w x + score (lowerRow r x) (pairedTest r w x) y ≤
    freq r w x + 2*freq r w y + 4*mean (kept r x) p (freq r w) := by
  have pos i : 0 ≤ massAt r w x i := sum_nonneg fun j _ => b.mass.pos j
  have g := ((b.paired_ok x y).transfer pos t c).1
  rw [trace_ground (erase_subset _ _)] at g
  have n := c.norm
  rw [trace_ground (erase_subset _ _)] at n
  have e : (∑ a ∈ kept r x, p a * score (traceRow r (kept r x)) (massAt r w x) a) =
      2 * mean (kept r x) p (freq r w) - size w := by
    have f : (∑ a ∈ kept r x, p a * score (traceRow r (kept r x)) (massAt r w x) a) =
        ∑ a ∈ kept r x, p a * (2 * freq r w a - size w) := by
      apply sum_congr rfl
      intro a ha
      rw [show score _ (massAt r w x) a = _ from push_score r w ha,score_freq]
    rw [f]
    simp only [mean,mul_sub,sum_sub_distrib,mul_left_comm (p _) 2,← sum_mul,n,one_mul,← mul_sum]
  rw [e] at g
  linarith only [g,paired_sum b.mass hy]

theorem Rows.two_laws (b : Rows r w)
    (t : Table (traceRow r (kept r x))) (c : Common (traceRow r (kept r x)) p)
    (l : Common (lowerRow r x) q) :
    3*size w + variation r w x ≤ blendValue r x p q (freq r w) := by
  have d : 0 ≤ mean (ground (lowerRow r x)) q (score (lowerRow r x) (pairedTest r w x)) :=
    l.safe _ (b.paired_mass x)
  have g := mean_bound (f := freq r w)
    (g := score (lowerRow r x) (pairedTest r w x))
    (k := 3*size w + variation r w x - freq r w x - 4*mean (kept r x) p (freq r w))
    (t := 2) l.pos l.norm (fun y hy => by
      linarith only [b.first_law t c (lower_ground r x hy)])
  unfold blendValue
  linarith only [d,g]

theorem Least.laws (b : Least r w) (hx : x ∈ ground r) :
    ∃ p q, Common (traceRow r (kept r x)) p ∧ Common (lowerRow r x) q ∧
      ∀ u, Mass r u → 3*size u + variation r u x ≤ blendValue r x p q (freq r u) := by
  obtain ⟨p,c⟩ := b.law (b.still_live hx) (erase_ssubset hx)
  obtain ⟨q,l⟩ := b.smaller (b.lower_table hx)
    ((card_le_card (lower_ground r x)).trans_lt (card_lt_card (erase_ssubset hx)))
  exact ⟨p,q,c,l,fun _ h => Rows.two_laws ⟨b.table,h⟩
    (b.table.project (b.still_live hx) (erase_subset _ _)) c l⟩
end
end Frankl
