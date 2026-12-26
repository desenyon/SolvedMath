module
public import Best.Reduction
@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ}

def scale (s : ℝ) (b : Fin n → ℝ) := (∑ i, b i)/s
def normalized (s : ℝ) (b : Fin n → ℝ) (i : Fin n) := b i / scale s b
def homog (s : ℝ) (N : Factor) : Factor :=
  fun n b => scale s b * N n (normalized s b)
def Homogeneous (N : Factor) : Prop :=
  ∀ n (b : Fin n → ℝ) (t : ℝ), 0 ≤ t → N n (fun i => t*b i) = t * N n b

theorem homog_scale (s : ℝ) (N : Factor) : Homogeneous (homog s N) := by
  intro n b t ht
  have hs : scale s (fun i => t*b i) = t*scale s b := by
    unfold scale; rw [←mul_sum,mul_div_assoc]
  unfold homog
  rw [hs]
  rcases ht.eq_or_lt with h|h
  · rw [←h]; simp
  have he : normalized s (fun i => t*b i) = normalized s b := by
    funext j
    unfold normalized; rw [hs,mul_div_mul_left _ _ h.ne']
  rw [he,mul_assoc]

theorem scale_nn {s : ℝ} (hs : 0 < s) {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    0 ≤ scale s b := div_nonneg (sum_nonneg fun j _ => hb j) hs.le

theorem scale_back {s : ℝ} (hs : 0 < s) {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (j : Fin n) :
    b j = scale s b * normalized s b j := by
  rcases (hb j).eq_or_lt with h|h
  · simp [normalized,←h]
  have hh : 0 < scale s b := div_pos (h.trans_le
    (single_le_sum (fun t _ => hb t) (mem_univ j))) hs
  exact (mul_div_cancel₀ _ hh.ne').symm

theorem perm_scale (s : ℝ) (hs : 0 < s) (A : Mat n) (hA : ∀ i j, 0 ≤ A i j) :
    perm A = (∏ i, scale s (A i)) * perm (fun i => normalized s (A i)) := by
  unfold perm weight
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun i _ => scale_back hs (hA i) _

theorem homog_valid {N : Factor} (hn : Valid N) {s : ℝ} (hs : 0 < s) :
    Valid (homog s N) := by
  refine ⟨fun n b hb => mul_nonneg (scale_nn hs hb)
    (hn.1 _ _ (fun j => div_nonneg (hb j) (scale_nn hs hb))),?_,?_⟩
  · intro r l b d hb h
    have he : scale s b = scale s d := by unfold scale; rw [pad_sum h]
    have hp : Pad (normalized s b) (normalized s d) := by
      obtain ⟨u,hu,hp⟩ := h
      refine ⟨u,fun i => ?_,fun j hj => hp j (fun hj' => hj ?_)⟩
      · unfold normalized; rw [hu,he]
      · simp [normalized,hj']
    unfold homog
    rw [he]
    have hh : ∀ j, 0 ≤ normalized s b j := fun j => div_nonneg (hb j) (scale_nn hs hb)
    exact congrArg (fun y => scale s d * y) (hn.2.1 hh hp)
  · intro n A hA
    unfold homog
    rw [perm_scale s hs A hA,prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (hn.2.2 n _ (fun i j => div_nonneg (hA i j) (scale_nn hs (hA i))))
      (prod_nonneg fun i _ => scale_nn hs (hA i))

theorem at_scale {a : Fin k → ℝ} (ha : ∀ t, 0 < a t) [Nonempty (Fin k)] (N : Factor) :
    homog (∑ t, a t) N k a = N k a := by
  have hs : 0 < ∑ t, a t := sum_pos (fun t _ => ha t) univ_nonempty
  have he : scale (∑ t, a t) a = 1 := div_self hs.ne'
  have hy : normalized (∑ t, a t) a = a := by funext i; simp [normalized,he]
  simp [homog,he,hy]

theorem lift_home {a : Fin k → ℝ} (ha : ∀ t, 0 < a t) [Nonempty (Fin k)]
    {N : Factor} (hn : Valid N) :
    ∃ M : Factor, Valid M ∧ Homogeneous M ∧ M k a = N k a :=
  ⟨_,homog_valid hn (sum_pos (fun t _ => ha t) univ_nonempty),homog_scale _ _,at_scale ha N⟩
end Best
