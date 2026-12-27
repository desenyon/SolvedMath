module
public import L.CosCut
@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory Filter Topology

def descend (s : ℝ) (n : ℕ) := s + (4-s)*(1/((n+1:ℕ)+1:ℝ))

theorem descend_inside {s : ℝ} (hs : s ∈ Ico 0 4) (n : ℕ) : descend s n ∈ Ioo s 4 := by
  unfold descend
  have h : 0 < 4-s := by linarith [hs.2]
  have he : 1/((n+1:ℕ)+1:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by push_cast;linarith)
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · nlinarith

theorem descend_mem {s : ℝ} (hs : s ∈ Ico 0 4) (n : ℕ) : descend s n ∈ Ioo 0 4 :=
  ⟨hs.1.trans_lt (descend_inside hs n).1,(descend_inside hs n).2⟩

theorem descend_limit (s : ℝ) : Tendsto (descend s) atTop (𝓝 s) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [descend,mul_zero,add_zero,Function.comp_def] using!
    (tendsto_const_nhds (x:=s)).add ((tendsto_const_nhds (x:=4-s)).mul h)

theorem descend_anti {s : ℝ} (hs : s ∈ Ico 0 4) : Antitone (descend s) := by
  intro i j hij
  have h : 0 < 4-s := by linarith [hs.2]
  unfold descend
  gcongr

structure Nested {α : Type} [MeasurableSpace α] (ν : Measure α) (X : α → ℝ) (A : ℝ → Set α) : Prop where
  coord : Measurable X
  bound : ∀ p, X p ∈ Icc (-2) 2
  sets : ∀ s ∈ Ioo 0 4, MeasurableSet (A s)
  finite : ∀ s ∈ Ioo 0 4, ν (A s) < ⊤
  dec : AntitoneOn A (Ioo 0 4)
  eval : ∀ (b : ℕ) s, s ∈ Ioo 0 4 → (∫ p in A s, X p^b ∂ν) = 2^b * cutTrace b s

variable {α : Type} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {A : ℝ → Set α}

def active (A : ℝ → Set α) (p : α) := insert (0:ℝ) {s ∈ Ioo 0 4 | p ∈ A s}
def vertical (A : ℝ → Set α) (p : α) := sSup (active A p)

omit [MeasurableSpace α] in
theorem active_bdd (A : ℝ → Set α) (p : α) : (4:ℝ) ∈ upperBounds (active A p) := by
  rintro s (rfl|h)
  · norm_num
  exact h.1.2.le

omit [MeasurableSpace α] in
theorem vertical_mem (A : ℝ → Set α) (p : α) : vertical A p ∈ Icc 0 4 :=
  ⟨le_csSup ⟨_,active_bdd A p⟩ (mem_insert _ _),
   csSup_le ⟨_,mem_insert _ _⟩ (active_bdd A p)⟩

namespace Nested
variable (h : Nested ν X A)
include h

theorem inc {s : ℝ} (hs : s ∈ Ico 0 4) : Monotone (fun n => A (descend s n)) :=
  fun _ _ hle => h.dec (descend_mem hs _) (descend_mem hs _) (descend_anti hs hle)

theorem above {s : ℝ} (hs : s ∈ Ico 0 4) :
    vertical A ⁻¹' Ioi s = ⋃ n, A (descend s n) := by
  ext p
  rw [mem_preimage,mem_Ioi,vertical,lt_csSup_iff ⟨_,active_bdd A p⟩ ⟨_,mem_insert _ _⟩,mem_iUnion]
  constructor
  · rintro ⟨t,rfl|ht,hst⟩
    · exact (hs.1.not_gt hst).elim
    obtain ⟨n,hn⟩ := ((descend_limit s).eventually (gt_mem_nhds hst)).exists
    exact ⟨n,h.dec (descend_mem hs n) ht.1 hn.le ht.2⟩
  · rintro ⟨n,hn⟩
    exact ⟨_,Or.inr ⟨descend_mem hs n,hn⟩,(descend_inside hs n).1⟩

theorem vertical_meas : Measurable (vertical A) := by
  apply measurable_of_Ioi
  intro s
  rcases lt_or_ge s 0 with hs|hs
  · rw [show vertical A ⁻¹' Ioi s = univ from eq_univ_of_forall fun p =>
      hs.trans_le (vertical_mem A p).1]
    exact MeasurableSet.univ
  rcases lt_or_ge s 4 with ht|ht
  · rw [h.above ⟨hs,ht⟩]
    exact MeasurableSet.iUnion (fun n => h.sets _ (descend_mem ⟨hs,ht⟩ n))
  rw [show vertical A ⁻¹' Ioi s = ∅ from eq_empty_of_forall_notMem fun p =>
    ((vertical_mem A p).2.trans ht).not_gt]
  exact MeasurableSet.empty
end Nested
end Lag
