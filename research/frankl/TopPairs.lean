import ProfileMatching
import CoveringCheck

/-! At the three-sevenths boundary the lower and projected common
laws impose separate constraints on the pairs at the top weight. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V} {p : V → ℝ}

theorem Common.full_count (c : Common r p) {s t : Finset X} (a : s ⊆ t)
    (h : ∀ i ∈ s, value r p i = 1) (e : ∑ i ∈ t, value r p i ≤ 0) :
    2 * s.card ≤ t.card := by
  have z : (∑ i ∈ t, if i ∈ s then (1:ℝ) else 0) = s.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr a]
  have q : (∑ _i ∈ t, (1:ℝ)) = t.card := by simp
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [← z,← q]
  apply sub_nonpos.mp
  rw [mul_sum,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) e
  intro i _
  by_cases k : i ∈ s
  · rw [h i k,ite_eq_left k];norm_num
  rw [ite_eq_right k]
  change _ ≤ tiltScore (ground r) p (r i)
  rw [tilt_formula _ _ _ c.norm]
  linarith only [show 0 ≤ ∑ j ∈ ground r ∩ r i, p j from sum_nonneg fun _ _ => c.pos _]

def highPairs (r : X → Finset V) (w : X → ℝ) (x : V) :=
  univ.filter fun i : Lower r x => upperAt r w x i.val = atRow r w (ground r)

theorem Boundary.pair_tight (b : Boundary r w) (hx : x ∈ ground r)
    (c : Common (lowerRow r x) p) :
    mean (ground (lowerRow r x)) p
      (score (lowerRow r x) (fun i => upperAt r w x i.val)) = 0 := by
  have z : mean (ground (lowerRow r x)) p (score (lowerRow r x) (testWeight r w x)) = 0 := by
    apply sum_eq_zero
    intro y hy
    rcases (c.pos y).eq_or_lt with h|h
    · rw [← h,zero_mul]
    rw [(b.fixed (b.tie hx c hy h)).1,mul_zero]
  have s : 0 ≤ mean (ground (lowerRow r x)) p
      (score (lowerRow r x) (fun i => upperAt r w x i.val)) :=
    c.safe _ ⟨fun _ => atRow_nonneg b.mass _,fun i j h =>
      upper_mono b.rows (i := i.val) (j := j.val) h⟩
  have a : 0 ≤ mean (ground (lowerRow r x)) p (score (lowerRow r x) (baseWeight r w x)) :=
    c.safe _ (b.rows.base_mass x)
  rw [Twins.expand] at z a s ⊢
  simp only [testWeight,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at z
  unfold baseWeight at a
  linarith only [s,z,a]

theorem Boundary.high_count (b : Boundary r w) (hx : x ∈ ground r)
    {s : Finset (Lower r x)} (a : s ⊆ highPairs r w x)
    (h : ∀ i ∈ s, ∀ y, ChoiceAt r w x y → y ∈ i.val.val) :
    2 * s.card ≤ (highPairs r w x).card := by
  obtain ⟨p,c⟩ := b.smaller (b.lower_table hx)
    ((card_le_card (lower_ground r x)).trans_lt (card_lt_card (erase_ssubset hx)))
  apply c.full_count a
  · intro i hi
    refine Eq.trans ?_ c.norm
    apply sum_congr rfl
    intro y hy
    rcases (c.pos y).eq_or_lt with k|k
    · simp [← k]
    simp [sign,lowerRow,h i hi y (b.tie hx c hy k)]
  apply c.lower_levels _ (b.pair_tight hx c)
  · intro i hi
    rw [(mem_filter.mp hi).2]
    exact b.top_positive
  · intro i j _ e hj
    exact mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp hj).2⟩
  exact ⟨fun _ => atRow_nonneg b.mass _,fun i j h =>
    upper_mono b.rows (i := i.val) (j := j.val) h⟩

theorem Boundary.four_high (b : Boundary r w) (hx : x ∈ ground r) :
    4 ≤ (highPairs r w x).card := by
  obtain ⟨k,f⟩ := full_lowest b.toLeast (b.minimal hx)
  obtain ⟨q,c⟩ := (b.one_drop hx).1
  obtain ⟨y,h⟩ := b.has_choice hx
  have ks : k ∈ profileSources r w x :=
    mem_biUnion.mpr ⟨y,mem_choices.mpr h,b.slice_top h f⟩
  obtain ⟨g,_,e⟩ := b.profile_matching c
  let i := g ⟨k,ks⟩
  obtain ⟨d,j,l,v⟩ := e ⟨k,ks⟩
  let u : Lower r x := ⟨i,l.1.1⟩
  let t : Lower r x := ⟨k,f.1.1⟩
  have ne : u ≠ t := fun a => d.2 (by change k.val ⊆ i.val
                                      rw [show i = k from congrArg Subtype.val a])
  have eq : upperAt r w x k = atRow r w (ground r) := by
    rw [upperAt,f.2,kept,insert_erase hx]
  have sub : ({u,t} : Finset (Lower r x)) ⊆ highPairs r w x := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,j.trans eq⟩
    exact mem_filter.mpr ⟨mem_univ _,eq⟩
  have pick (m) (hm : m ∈ ({u,t} : Finset (Lower r x))) (z) (hz : ChoiceAt r w x z) :
      z ∈ m.val.val := by
    have a : z ∈ k.val := by rw [f.2];exact hz.other
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact (v z hz).mpr a
    exact a
  have C := b.high_count hx sub pick
  rw [card_pair ne] at C
  exact C
end
end Frankl
