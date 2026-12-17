import Boxes
/-! No common fractional
witness exists for paired and projected traces or for the full avoiding subfamily. -/
open Finset
namespace Frankl.Obstacle
def P : Family := box red ∪ box blue
def B : Family := insert univ (box red)
def T : Family := B.erase ∅

theorem red_closed : Closed (box red) := by
  intro _ h _ j
  exact box_union base.2.2.2.2.2.1 h j

theorem b_closed : Closed B := by
  intro S h T j
  rcases mem_insert.mp h with rfl|h
  · simp [B]
  rcases mem_insert.mp j with rfl|j
  · simp [B]
  exact mem_insert_of_mem (red_closed h j)

theorem p_closed : Closed P := by
  intro S h T j
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp j with j|j
  · exact mem_union_left _ (red_closed h j)
  · exact mem_union_right _ (box_union base.2.2.2.2.2.2.1 h j)
  · rw [union_comm]
    exact mem_union_right _ (box_union base.2.2.2.2.2.2.1 j h)
  exact mem_union_right _ (box_union blue_closed h j)

theorem sub : B ⊆ P := by
  intro S h
  rcases mem_insert.mp h with rfl|l
  · exact mem_union_right _ blue_top
  exact mem_union_left _ l

theorem empty_B : ∅ ∈ B := mem_insert_of_mem red_empty
theorem red_ne : univ ∉ box red := fun e => disjoint_left.mp apart e blue_top

theorem counts : P.card = 6436375 ∧ B.card = 33 ∧ T.card = 32 := by
  have r := base.1
  have e := base.2.1
  have a : P.card = 6436375 := by
    rw [P,card_union_of_disjoint apart,box_card,box_card,r,e]
    decide
  have b : B.card = 33 := by
    rw [B,card_insert_of_notMem red_ne,box_card,r]
    decide
  exact ⟨a,b,by rw [T,card_erase_of_mem empty_B,b]⟩

def gap (G : Family) (y : U) := ∑ S ∈ G, sign y S

theorem negative (y : U) :
    30 * gap P y + 3917774 * gap T y < 0 ∧ 30 * gap P y + 3917774 * gap B y < 0 := by
  obtain ⟨i,z⟩ := y
  have p : gap P (i,z) = (∑ a ∈ red, sign z a) * 16 +
      (∑ a ∈ blue, sign z a) * 279841 := by
    rw [gap,P,sum_union apart,box_sum,box_sum,base.1,base.2.1]
    norm_num
  have b : gap B (i,z) = 1 + (∑ a ∈ red, sign z a)*16 := by
    rw [gap,B,sum_insert red_ne,box_sum,base.1]
    have : sign (i,z) univ = 1 := by simp [sign]
    rw [this]
    norm_num
  have t : gap T (i,z) = gap B (i,z)+1 := by
    rw [gap,T,sum_erase_eq_sub empty_B,gap]
    have : sign (i,z) ∅ = -1 := by simp [sign]
    rw [this,sub_neg_eq_add]
  have c := base.2.2.2.2.2.2.2 z
  omega

noncomputable section
def Shares (G H : Family) : Prop :=
  ∃ p : U → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
    0 ≤ ∑ y, p y * (gap G y : ℝ) ∧ 0 ≤ ∑ y, p y * (gap H y : ℝ)

theorem separate (G : Family) (d : ∀ y, 30 * gap P y + 3917774 * gap G y < 0) :
    ¬Shares P G := by
  rintro ⟨p,h,s,u,v⟩
  have lo (y) : 30 * (gap P y:ℝ) + 3917774 * (gap G y:ℝ) ≤ -1 := by
    have l : 30 * gap P y + 3917774 * gap G y ≤ -1 := by have := d y;omega
    exact_mod_cast l
  have lim := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (lo i) (h i)
  simp only [mul_add,mul_left_comm (p _) (30:ℝ),mul_left_comm (p _) (3917774:ℝ),
    sum_add_distrib,← mul_sum,← sum_mul,s] at lim
  linarith only [lim,u,v]

theorem clash : ¬Shares P T ∧ ¬Shares P B :=
  ⟨separate T (fun y => (negative y).1),separate B (fun y => (negative y).2)⟩
end
end Frankl.Obstacle
