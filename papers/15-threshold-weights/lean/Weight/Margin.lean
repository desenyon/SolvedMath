module

public import Weight.Threshold

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {X : Type} {P : Submodule ℝ (X → ℝ)}

def Margin (p q : X → ℝ) := ∀ x, (p x = 0 → q x = 0) ∧
  (0 < p x → 1 ≤ q x) ∧ (p x < 0 → q x ≤ -1)

theorem margin_abs {p q : X → ℝ} (hm : Margin p q) (x : X) (h : q x ≠ 0) :
    1 ≤ |q x| := by
  rcases lt_trichotomy (p x) 0 with ht|ht|ht
  · exact (neg_le_abs _).trans' (by linarith [(hm x).2.2 ht])
  · exact (h ((hm x).1 ht)).elim
  · exact ((hm x).2.1 ht).trans (le_abs_self _)

variable [Fintype X]

theorem normalize {p : X → ℝ} (hp : p ∈ P) : ∃ q ∈ P, Margin p q := by
  classical
  let s := univ.filter fun x => p x ≠ 0
  rcases s.eq_empty_or_nonempty with he|hn
  · refine ⟨0,P.zero_mem,?_⟩
    intro x
    have h : p x = 0 := by
      by_contra h
      have : x ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [he] at this
    simp [h]
  obtain ⟨x,hx,hm⟩ := exists_min_image s (fun x => |p x|) hn
  have hh := abs_pos.mpr (mem_filter.mp hx).2
  refine ⟨|p x|⁻¹ • p, P.smul_mem _ hp,?_⟩
  intro y
  simp only [Pi.smul_apply,smul_eq_mul]
  refine ⟨fun h => by rw [h,mul_zero],?_,?_⟩
  · intro h
    have he := hm y (mem_filter.mpr ⟨mem_univ _,h.ne'⟩)
    rwa [le_inv_mul_iff₀ hh,mul_one,← abs_of_pos h]
  · intro h
    have he := hm y (mem_filter.mpr ⟨mem_univ _,h.ne⟩)
    rw [inv_mul_le_iff₀ hh]
    rw [abs_of_neg h] at he
    linarith

theorem step_margin {p q a : X → ℝ} (hm : Margin p q)
    (ha : ∀ x, q x = 0 → a x = 0) (hn : ∃ x, a x ≠ 0) :
    ∃ (t : ℝ) (x : X), Margin p (q + t • a) ∧ a x ≠ 0 ∧ |(q + t • a) x| = 1 := by
  classical
  let s := univ.filter fun x => a x ≠ 0
  obtain ⟨w,hw⟩ := hn
  obtain ⟨x,hx,hl⟩ := exists_min_image s (fun y => (|q y|-1)/|a y|)
    ⟨w,mem_filter.mpr ⟨mem_univ w,hw⟩⟩
  have hax := (mem_filter.mp hx).2
  have hqx : q x ≠ 0 := fun h => hax (ha _ h)
  let c : ℝ := if 0 < q x then 1 else -1
  have he : |c| = 1 ∧ |c-q x| = |q x|-1 := by
    unfold c
    have hg := margin_abs hm x hqx
    rcases hqx.lt_or_gt with h|h
    · rw [abs_of_neg h] at hg
      rw [ite_eq_right h.not_gt,abs_of_neg h,abs_of_nonneg (by linarith : 0 ≤ -1 - q x)]
      constructor <;> first | norm_num;done | ring
    · rw [abs_of_pos h] at hg
      rw [ite_eq_left h,abs_of_pos h,abs_of_nonpos (by linarith : 1 - q x ≤ 0)]
      constructor <;> norm_num
  let t := (c-q x)/a x
  refine ⟨t,x,?_,hax,?_⟩
  · intro y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hy : a y = 0
    · simpa [hy] using hm y
    have ht : |t * a y| ≤ |q y|-1 := by
      rw [abs_mul,show |t| = (|q x|-1)/|a x| by unfold t; rw [abs_div,he.2]]
      exact (le_div_iff₀ (abs_pos.mpr hy)).mp (hl y (mem_filter.mpr ⟨mem_univ _,hy⟩))
    obtain ⟨hlow,hhigh⟩ := abs_le.mp ht
    refine ⟨fun h => (hy (ha y ((hm y).1 h))).elim,?_,?_⟩
    · intro h
      have hh := (hm y).2.1 h
      rw [abs_of_pos (by linarith : 0 < q y)] at hlow
      linarith
    · intro h
      have hh := (hm y).2.2 h
      rw [abs_of_neg (by linarith : q y < 0)] at hhigh
      linarith
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,div_mul_cancel₀ _ hax]
    convert he.1 using 2
    ring

variable [DecidableEq X]

theorem tight {p : X → ℝ} (hp : p ∈ P) :
    ∃ (s : Finset X) (q : X → ℝ), Free P s ∧ q ∈ P ∧ Margin p q ∧
      (∀ x ∈ s, |q x| ≤ 1) ∧ ∀ a ∈ P, (∀ x ∈ s, a x = 0) → a = 0 := by
  classical
  let good (s : Finset X) := Free P s ∧ ∃ q ∈ P, Margin p q ∧ (∀ x ∈ s, |q x| ≤ 1)
  let U := univ.filter good
  obtain ⟨q₀,h₀,hm₀⟩ := normalize hp
  obtain ⟨s,hs,hmax⟩ := exists_max_image U Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,free_empty P,q₀,h₀,hm₀,by simp⟩⟩
  obtain ⟨hf,q,hq,hm,hb⟩ := (mem_filter.mp hs).2
  refine ⟨s,q,hf,hq,hm,hb,?_⟩
  intro a ha hz
  have add (x : X) (hx : a x ≠ 0) (t : ℝ) (ht : Margin p (q + t • a))
      (he : |(q + t • a) x| ≤ 1) : False := by
    have hh : insert x s ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _,hf.add_sample ha hz hx,
        q + t • a,P.add_mem hq (P.smul_mem t ha),ht,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl|hin
      · exact he
      · simpa [hz y hin] using hb y hin
    have hc := hmax _ hh
    rw [card_insert_of_notMem (fun h => hx (hz _ h))] at hc
    omega
  by_contra hn
  have h0 (x : X) (he : q x = 0) : a x = 0 := by
    by_contra h
    exact add x h 0 (by simpa using hm) (by simp [he])
  obtain ⟨t,x,ht,hx,he⟩ := step_margin hm h0 (Function.ne_iff.mp hn)
  exact add x hx t ht he.le

end Weight
