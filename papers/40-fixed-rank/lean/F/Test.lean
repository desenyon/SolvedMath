module
public import R.Signature
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Fixed
open Real Finset
abbrev K (ι : Type) := ι → ι → ℝ
variable {ι : Type} [Fintype ι] {a : K ι}

def val (a x : K ι) := ∑ i, ∑ j, a i j * x i j

def edge (w : ι → ℝ) (H : K ι) : K ι :=
  fun i j => w i + w j - 2 * w i * w j * H i j

def Good (a H : K ι) := ∀ w : ι → ℝ, (∀ i, w i ∈ Set.Icc (0:ℝ) 1) → val a (edge w H) ≤ 0

def sep (f : ι → Bool) : K ι := fun i j => if f i = f j then 0 else 1

structure Test (a : K ι) : Prop where
  diag : ∀ i, a i i = 0
  cut : ∀ f, val a (sep f) ≤ 0

theorem val_mixed (a x y z : K ι) (c d : ℝ) (h : ∀ i j, a i j ≠ 0 →
    z i j = c*x i j+d*y i j) : val a z = c*val a x + d*val a y := by
  unfold val
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : a i j = 0
  · simp [he]
  rw [h _ _ he]; ring

theorem Test.one (ha : Test a) : Good a (fun _ _ => 1) := by
  classical
  intro w hw
  let s := fun w : ι → ℝ => univ.filter fun i => w i ≠ 0 ∧ w i ≠ 1
  induction h : #(s w) using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hn : (s w).Nonempty
    · obtain ⟨k,hk⟩ := hn
      let v (x : ℝ) (i : ι) := if i=k then x else w i
      have hx (x : ℝ) (e : x = 0 ∨ x = 1) : val a (edge (v x) (fun _ _ => 1)) ≤ 0 := by
        have hs : s (v x) ⊂ s w := by
          refine ⟨fun i hi => ?_,fun hh => ?_⟩
          · by_cases hei : i=k
            · rcases e with rfl|rfl <;> simp [s,v,hei] at hi
            simpa [s,v,hei] using hi
          · have ht := hh hk
            rcases e with rfl|rfl <;> simp [s,v] at ht
        exact ih _ (h ▸ card_lt_card hs) _ (fun i => by
          unfold v; split
          · rcases e with rfl|rfl <;> simp
          exact hw _) rfl
      rw [val_mixed a (edge (v 0) (fun _ _ => 1)) (edge (v 1) (fun _ _ => 1)) _
        (1-w k) (w k) (by
          intro i j hij
          have hh : i ≠ k ∨ j ≠ k := by
            by_contra! h
            exact hij (by rw [h.1,h.2,ha.diag])
          by_cases hi : i=k <;> by_cases hj : j=k
          · exact (hh.elim (· hi) (· hj)).elim
          all_goals simp [edge,v,hi,hj]; ring)]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw k).2) (hx _ (.inl rfl)))
        (mul_nonpos_of_nonneg_of_nonpos (hw k).1 (hx _ (.inr rfl)))
    · have hb (i : ι) : w i = 0 ∨ w i = 1 := by
        by_contra! hh
        exact hn ⟨i,mem_filter.mpr ⟨mem_univ i,hh⟩⟩
      let f := fun i => decide (w i = 1)
      have he : edge w (fun _ _ => 1) = sep f := by
        funext i j
        rcases hb i with hi|hi <;> rcases hb j with hj|hj <;> norm_num [edge,sep,f,hi,hj]
      rw [he]
      exact ha.cut _

theorem Good.split {H : K ι} (hg : Good a H) (f : ι → Bool) :
    Good a (fun i j => if f i = f j then H i j else 0) := by
  intro w hw
  let v := fun b i => if f i = b then w i else 0
  have he (b : Bool) (i : ι) : v b i ∈ Set.Icc (0:ℝ) 1 := by
    unfold v; split; exact hw _; simp
  rw [val_mixed a (edge (v false) H) (edge (v true) H) _ 1 1 (by
    intro i j _
    cases hi : f i <;> cases hj : f j <;> simp [edge,v,hi,hj,add_comm])]
  simpa using add_nonpos (hg _ (he false)) (hg _ (he true))

def Acts (a D : K ι) := ∀ t : ℝ, 0 ≤ t → ∀ H, Good a H →
  Good a (fun i j => H i j * exp (-t * D i j))

theorem acts_zero : Acts a 0 := by
  intro t _ H hH
  simpa using hH

theorem Acts.add {X Y : K ι} (hx : Acts a X) (hy : Acts a Y) : Acts a (X+Y) := by
  intro t ht H hh
  simpa only [Pi.add_apply,mul_add,exp_add,mul_assoc] using hy t ht _ (hx t ht H hh)

theorem Acts.smul {X : K ι} (hx : Acts a X) {c : ℝ} (hc : 0 ≤ c) : Acts a (c • X) := by
  intro t ht H hh
  simpa only [Pi.smul_apply,smul_eq_mul,neg_mul,mul_assoc] using hx _ (mul_nonneg ht hc) _ hh

theorem acts_sep (f : ι → Bool) : Acts a (sep f) := by
  intro t ht H hh w hw
  let G : K ι := fun i j => if f i = f j then H i j else 0
  rw [val_mixed a (edge w H) (edge w G) _ (exp (-t)) (1-exp (-t)) (by
    intro i j _
    by_cases h : f i = f j <;> simp [sep,edge,G,h] <;> ring)]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hh w hw))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
      (hh.split f w hw))

theorem acts_abs (x : ι → ℝ) : Acts a (fun i j => |x i - x j|) := by
  classical
  let s := univ.image x
  by_cases h : ∃ b ∈ s, ∃ c ∈ s, b < c
  · obtain ⟨b,hb,c,hc,hbc⟩ := h
    obtain ⟨m,hm,hmin⟩ := exists_min_image s id ⟨b,hb⟩
    have hmc : m < c := lt_of_le_of_lt (hmin b hb) hbc
    obtain ⟨u,hu,hnext⟩ := exists_min_image (s.erase m) id
      ⟨c, mem_erase.mpr ⟨hmc.ne',hc⟩⟩
    have hmu : m < u := lt_of_le_of_ne (hmin u (mem_erase.mp hu).2) (mem_erase.mp hu).1.symm
    have he (i : ι) (hi : x i ≠ m) : u ≤ x i :=
      hnext _ (mem_erase.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩)
    let y := fun i => if x i = m then u else x i
    have hlt : #(univ.image y) < #(univ.image x) := by
      refine lt_of_le_of_lt (card_le_card (show univ.image y ⊆ s.erase m from ?_))
        (card_erase_lt_of_mem hm)
      intro l hl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
      unfold y; split
      · exact hu
      · exact mem_erase.mpr ⟨by assumption,mem_image_of_mem _ hi⟩
    have hy : Acts a (fun i j => |y i - y j|) := acts_abs y
    let f := fun i => decide (x i = m)
    have e : (fun i j => |x i-x j|) = (fun i j => |y i-y j|) + (u-m) • sep f := by
      funext i j
      by_cases hi : x i = m <;> by_cases hj : x j = m <;>
        simp [sep,f,y,hi,hj]
      · rw [abs_of_nonpos (by linarith [he j hj] : m-x j ≤ 0),
          abs_of_nonpos (by linarith [he j hj] : u-x j ≤ 0)]; ring
      · rw [abs_of_nonneg (by linarith [he i hi] : 0 ≤ x i-m),
          abs_of_nonneg (by linarith [he i hi] : 0 ≤ x i-u)]; ring
    rw [e]
    exact hy.add ((acts_sep f).smul (sub_nonneg.mpr hmu.le))
  · have ht (i j : ι) : x j ≤ x i := le_of_not_gt fun h' =>
      h ⟨_,mem_image_of_mem _ (mem_univ i),_,mem_image_of_mem _ (mem_univ j),h'⟩
    have e : (fun i j => |x i-x j|) = (0 : K ι) := by
      funext i j
      rw [le_antisymm (ht i j) (ht j i)]
      simp
    rw [e]; exact acts_zero
termination_by #(univ.image x)
decreasing_by exact hlt
