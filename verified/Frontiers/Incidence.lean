import Frontiers.Network
import Stars.Graph
import Stars.Holder

/-! Sign cancellation on the actual incidence sets of an arbitrary graph. -/
noncomputable section
namespace Four
open Finset Stars
variable {E V : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V]

omit [DecidableEq E] [Fintype E] in
lemma chi_shift (s : Finset E) (t x : E → Bool) :
    chi s (shift t x) = chi s t * chi s x := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [shift]
  cases t i <;> cases x i <;> norm_num [sgn]

lemma shifted (f : (E → Bool) → ℝ) (s : Finset E) (t : E → Bool) :
    coeff (fun x => f (shift t x)) s = chi s t * coeff f s := by
  unfold coeff
  rw [← av_shift t (fun x => f (shift t x) * chi s x)]
  have inv (x : E → Bool) : shift t (shift t x) = x := by funext i;simp [shift]
  simp_rw [inv,chi_shift,← av_mul]
  apply Stars.cong;intro;ring

omit [Fintype E] in
lemma one_sign (s : Finset E) (e : E) :
    chi s (fun j => decide (j = e)) = if e ∈ s then -1 else 1 := by
  simp [chi,sgn,prod_ite_eq']

lemma outside (f : (E → Bool) → ℝ) (s : Finset E) {e : E}
    (he : e ∈ s) (hf : ∀ x, f (flip e x) = f x) : coeff f s = 0 := by
  have h := shifted f s (fun j => decide (j = e))
  change coeff (fun x => f (flip e x)) s = _ at h
  simp only [hf,one_sign,if_pos he] at h
  linarith

lemma paired (G : Host V E) (s : V → Finset E)
    (sub : ∀ i, s i ⊆ G.inc univ i) (h : av (character s) ≠ 0) (e : E) :
    e ∈ s (G.a e) ↔ e ∈ s (G.b e) := by
  let t := fun j => decide (j = e)
  have q : (∏ i, chi (s i) t) = 1 := by
    have z := av_shift t (character s)
    unfold character at z
    simp_rw [chi_shift,prod_mul_distrib,av_mul] at z
    exact mul_right_cancel₀ h (z.trans (one_mul _).symm)
  rw [← prod_subset (subset_univ ({G.a e,G.b e} : Finset V)) (f:=fun i => chi (s i) t)
    (by
      intro i _ hn
      apply (one_sign _ e).trans
      exact if_neg (fun he => hn (by simpa using (mem_filter.mp (sub i he)).2)))] at q
  simp only [t,prod_insert (show G.a e ∉ ({G.b e} : Finset V) by simp [G.loopless e]),
    prod_singleton,one_sign] at q
  by_cases a : e ∈ s (G.a e) <;> by_cases b : e ∈ s (G.b e) <;> norm_num [a,b] at *

def endFlip (G : Host V E) (i : V) (e : E) := decide (i = G.b e)

lemma matched (G : Host V E) (s : V → Finset E)
    (sub : ∀ i, s i ⊆ G.inc univ i) (h : av (character s) ≠ 0) :
    ∃ u : Finset E, ∀ i, s i = G.inc u i := by
  refine ⟨univ.filter (fun e => e ∈ s (G.a e)),?_⟩
  intro i;ext e
  constructor
  · intro he
    have a := (mem_filter.mp (sub i he)).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩, a⟩
    rcases a with rfl|rfl
    · exact he
    · exact (paired G s sub h e).mpr he
  · intro he
    obtain ⟨ha,rfl|rfl⟩ := mem_filter.mp he
    · exact (mem_filter.mp ha).2
    · exact (paired G s sub h e).mp (mem_filter.mp ha).2

omit [Fintype E] [DecidableEq E] in
lemma hand (G : Host V E) (u : Finset E) :
    ∑ i, (G.inc u i).card = 2 * u.card := by
  have z := G.incidence u (fun _ _ => (2:ℕ))
  simp only [prod_const,prod_pow_eq_pow_sum,← pow_two,← pow_mul] at z
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) z

lemma cancel (G : Host V E) (s : V → Finset E) (sub : ∀ i, s i ⊆ G.inc univ i)
    (h : av (character s) ≠ 0) (ev : ∀ i, (s i).card % 2 = 0) :
    (∏ i, chi (s i) (endFlip G i)) = ∏ i, (-1:ℝ)^((s i).card/2) := by
  obtain ⟨u,eq⟩ := matched G s sub h
  have n : (∑ i, (s i).card / 2) = u.card := by
    have a := hand G u
    have b : 2 * (∑ i, (s i).card / 2) = ∑ i, (G.inc u i).card := by
      rw [mul_sum]
      apply sum_congr rfl;intro i _
      have k := ev i
      rw [← eq]
      omega
    omega
  rw [prod_pow_eq_pow_sum,n]
  simp only [eq,chi]
  rw [G.incidence u (fun i e => sgn (endFlip G i e))]
  simp [endFlip,sgn,G.loopless]

/-- After switching one end of each edge, every surviving Fourier
product is the absolute value of the original product. -/
theorem switch_graph (G : Host V E) (f g : V → (E → Bool) → ℝ)
    (support : ∀ i s, ¬s ⊆ G.inc univ i → coeff (g i) s = 0)
    (odd : ∀ i s, s.card % 2 ≠ 0 → coeff (g i) s = 0)
    (rule : ∀ i s, |coeff (f i) s| = (-1:ℝ)^(s.card/2) * coeff (g i) s) :
    av (fun x => ∏ i, f i x) ≤ av (fun x => ∏ i, g i (shift (endFlip G i) x)) := by
  refine switched f (fun i x => g i (shift (endFlip G i) x)) ?_
  intro s h
  simp only [abs_prod,rule,shifted,prod_mul_distrib]
  by_cases z : ∃ i, coeff (g i) (s i) = 0
  · obtain ⟨i,hi⟩ := z
    rw [prod_eq_zero (f:=fun j => coeff (g j) (s j)) (mem_univ i) hi,mul_zero,mul_zero]
  push_neg at z
  rw [cancel G s (fun i => of_not_not (fun a => z i (support i _ a))) h
    (fun i => of_not_not (fun a => z i (odd i _ a)))]

theorem constant_bound (G : Host V E) (f : V → (E → Bool) → ℝ)
    (support : ∀ i s, ¬s ⊆ G.inc univ i → coeff (f i) s = 0)
    (odd : ∀ i s, s.card % 2 ≠ 0 → coeff (f i) s = 0)
    (rule : ∀ i s, 0 ≤ (-1:ℝ)^(s.card/2) * coeff (f i) s) :
    (∏ i, av (f i)) ≤ av (fun x => ∏ i, f i (shift (endFlip G i) x)) := by
  let g i x := f i (shift (endFlip G i) x)
  let c (s : V → Finset E) := (∏ i, coeff (g i) (s i)) * av (character s)
  have nn (s) : 0 ≤ c s := by
    by_cases h : av (character s) = 0
    · simp [c,h]
    apply mul_nonneg _ (positive s)
    simp only [g,shifted,prod_mul_distrib]
    by_cases z : ∃ i, coeff (f i) (s i) = 0
    · obtain ⟨i,hi⟩ := z
      rw [prod_eq_zero (f:=fun j => coeff (f j) (s j)) (mem_univ i) hi,mul_zero]
    push_neg at z
    rw [cancel G s (fun i => of_not_not (fun a => z i (support i _ a))) h
      (fun i => of_not_not (fun a => z i (odd i _ a))), ← prod_mul_distrib]
    exact prod_nonneg fun i _ => rule i _
  have ct : c (fun _ => ∅) = ∏ i, av (f i) := by
    simp only [c, g, shifted]
    unfold character
    simp [coeff,chi]
  change _ ≤ av (fun x => ∏ i, g i x)
  rw [expansion,← ct]
  exact single_le_sum (f:=c) (fun i _ => nn i) (mem_univ _)
end Four
