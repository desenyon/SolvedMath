import Frontiers.Balance
import Frontiers.Four

/-! From the local truth functions on arbitrary finite edge sets to
the integer comparisons, including the degree-four correction. -/
noncomputable section
namespace Four
open Stars Finset Ice
variable {E : Type} [Fintype E] [DecidableEq E]

def transform : ℕ → ℕ → (ℕ → ℤ) → ℤ
| 0, _, f => f 0
| n+1, k, f => transform n (k-1) f +
    (if k = 0 then 1 else -1) * transform n (k-1) (fun j => f (j+1))

def rad (s : Finset E) (f : ℕ → ℤ) (x : E → Bool) : ℝ := f (ones s x)

omit [Fintype E] in
lemma ignore (s : Finset E) (e : E) (h : e ∉ s) (x : E → Bool) :
    ones s (Stars.flip e x) = ones s x ∧ chi s (Stars.flip e x) = chi s x := by
  have a (j) (hj : j ∈ s) : Stars.flip e x j = x j := by
    have z : j ≠ e := by rintro rfl; contradiction
    simp [Stars.flip,shift,z]
  exact ⟨congrArg Finset.card (filter_congr (fun j hj => by rw [a j hj])),
    prod_congr rfl fun j hj => by rw [a j hj]⟩

lemma rad_out (s t : Finset E) (f : ℕ → ℤ) (h : ¬t ⊆ s) :
    coeff (rad s f) t = 0 := by
  obtain ⟨e,he,hne⟩ := not_subset.mp h
  exact outside _ _ he fun x => by unfold rad; rw [(ignore s e hne x).1]

lemma radial (s t : Finset E) (f : ℕ → ℤ) (h : t ⊆ s) :
    coeff (rad s f) t = (transform s.card t.card f : ℝ) / 2^s.card := by
  induction s using Finset.strongInductionOn generalizing t f
  rename_i s ih
  by_cases z : s = ∅
  · have tt : t = ∅ := card_eq_zero.mp (by simpa [z] using card_le_card h)
    simp [tt,z,coeff,rad,ones,chi,transform]
  obtain ⟨e,he,c⟩ : ∃ e ∈ s, t.card ≠ 0 → e ∈ t := by
    by_cases u : t = ∅
    · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr z
      exact ⟨e,he,by simp [u]⟩
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr u
    exact ⟨e,h he,fun _ => he⟩
  let a := s.erase e
  let b := t.erase e
  have ha : e ∉ a := not_mem_erase _ _
  have hb : e ∉ b := not_mem_erase _ _
  have r : b ⊆ a := erase_subset_erase e h
  have ka : s.card = a.card+1 := (card_erase_add_one he).symm
  have kb : b.card = t.card-1 := by
    by_cases u : t.card = 0
    · simp [b,card_eq_zero.mp u]
    exact card_erase_of_mem (c u)
  let m : ℤ := if t.card = 0 then 1 else -1
  have v (x : E → Bool) : chi t x = (if x e then (m:ℝ) else 1) * chi b x := by
    by_cases u : t.card = 0
    · simp [m,b,card_eq_zero.mp u]
    rw [show chi t x = sgn (x e) * chi b x from
      (mul_prod_erase t (fun i => sgn (x i)) (c u)).symm]
    simp [sgn,m,u]
  have w (x : E → Bool) : ones s x = if x e then ones a x + 1 else ones a x := by
    have ex : e ∉ a.filter (fun j => x j = true) := fun hh => ha (mem_filter.mp hh).1
    rw [show s = insert e a from (insert_erase he).symm]
    cases p : x e <;> simp [ones,filter_insert,p,ex]
  let g (j : ℕ) := f (j+1)
  let p x := rad s f x * chi t x
  have eq (x : E → Bool) : p x + p (Stars.flip e x) =
      rad a f x * chi b x + (m:ℝ) * (rad a g x * chi b x) := by
    unfold p rad g
    rw [w,w,v,v,(ignore a e ha x).1,(ignore b e hb x).2,
      show Stars.flip e x e = !(x e) by simp [Stars.flip,shift]]
    cases i : x e <;> simp <;> ring
  have l := Stars.cong eq
  rw [av_add,av_flip,av_add,av_mul] at l
  change coeff (rad s f) t + coeff (rad s f) t = coeff (rad a f) b +
    (m:ℝ) * coeff (rad a g) b at l
  rw [ih a (erase_ssubset he) _ f r, ih a (erase_ssubset he) _ g r,kb] at l
  rw [ka,transform,pow_succ]
  change _ = ((transform a.card (t.card-1) f + m * transform a.card (t.card-1) g : ℤ) : ℝ) / _
  push_cast
  rw [div_mul_eq_div_div,add_div,mul_div_assoc]
  linarith

def profile (d r u k : ℕ) : Bool :=
  let a := transform r k (before d r u)
  let b := transform r k (after d r u)
  decide (|a| = (-1:ℤ)^(k/2)*b ∧ (k%2 ≠ 0 → b=0))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem profiles : (rg 5).all (fun d => (rg d).all (fun r =>
    (rg (d-r)).all fun u => (rg r).all (profile d r u))) = true := by decide +kernel

lemma prof (d r u k : ℕ) (hd : d ≤ 5) (hr : r ≤ d) (hu : u ≤ d-r) (hk : k ≤ r) :
    |transform r k (before d r u)| = (-1:ℤ)^(k/2)*transform r k (after d r u) ∧
    (k%2 ≠ 0 → transform r k (after d r u) = 0) := by
  have h := profiles
  simp only [rg,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at h
  exact of_decide_eq_true (h d hd r hr u hu k hk)

lemma actual (d u : ℕ) (s t : Finset E) (hd : d ≤ 5) (hr : s.card ≤ d)
    (hu : u ≤ d-s.card) :
    |coeff (rad s (before d s.card u)) t| =
      (-1:ℝ)^(t.card/2) * coeff (rad s (after d s.card u)) t ∧
    (t.card%2 ≠ 0 → coeff (rad s (after d s.card u)) t = 0) := by
  by_cases h : t ⊆ s
  · rw [radial _ _ _ h,radial _ _ _ h]
    have z := prof _ _ _ _ hd hr hu (card_le_card h)
    constructor
    · rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^s.card),← mul_div_assoc]
      congr 1
      exact_mod_cast z.1
    · intro p;rw [z.2 p];norm_num
  · simp [rad_out s t _ h]
end Four
