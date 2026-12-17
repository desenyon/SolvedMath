import Fill

/-! The ordinary member of the first block pays for every deficit
of the red member. Extra all-red rows provide a uniform surplus. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ}

abbrev cr (b : Node d n) := credit (rows (P d n)) (pt d n) fill b
abbrev cz (j : Fin d) (b : Node d n) :=
  credit (rows (P d n)) (ordinary n j) (blueMap j) b

theorem blue_nonneg (j : Fin d) (b : Node d n) : 0 ≤ cz j b := by
  have h (i : Node d n) : ordinary n j ∈ rows (P d n) (blueMap j i) := mem_insert_self _ _
  by_cases m : ordinary n j ∈ b.val
  · have q : (requests (rows (P d n)) (ordinary n j) (blueMap j) b).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha c hc
      obtain ⟨u,e⟩ := request_iff.mp ha
      obtain ⟨v,f⟩ := request_iff.mp hc
      have g := congrArg (fun l => l.val.erase (ordinary n j)) (e.trans f.symm)
      apply Subtype.ext
      simpa only [blueMap,erase_insert u,erase_insert v,rows] using g
    unfold cz credit
    rw [ite_eq_left (show ordinary n j ∈ rows (P d n) b from m)]
    exact sub_nonneg.mpr (by exact_mod_cast q)
  exact (credit_of_absent h m).ge

theorem extra_blue (j : Fin d) {b : Node d n} (m : pt d n ∈ b.val)
    (e : b.val ∉ box n (high d)) : cz j b = 1 := by
  have l := (mem_union.mp b.property).resolve_right e
  have q : ordinary n j ∈ rows (P d n) b := ordinary_iff.mp l 0 m _
  have z : requests (rows (P d n)) (ordinary n j) (blueMap j) b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨u,h⟩ := request_iff.mp ha
    have eq : insert (ordinary n j) a.val = b.val := congrArg Subtype.val h
    have r : pt d n ∈ a.val := by
      rw [← eq] at m
      simpa [pt,ordinary] using m
    have k := (mem_union.mp a.property).resolve_right (fun o => e
      (red_iff.mpr (fun i => by rw [← eq]; exact mem_insert_of_mem (red_iff.mp o i))))
    exact u (ordinary_iff.mp k 0 r _)
  simp only [cz,credit,q,ite_true,z,card_empty,Nat.cast_zero,sub_zero]

def factor (d : ℕ) : ℝ := 2^d-1

theorem factor_pos (d : ℕ) : 0 ≤ factor d :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

def rest (j : Fin d) (a : Node d n) := cr a + factor d * cz j a

theorem rest_nonneg (j : Fin d) (b : Node d n) : 0 ≤ rest j b := by
  have z := mul_nonneg (factor_pos d) (blue_nonneg j b)
  unfold rest
  by_cases m : pt d n ∈ b.val
  · have q : pt d n ∈ rows (P d n) b := m
    unfold cr credit
    rw [ite_eq_left q]
    by_cases h : b.val ∈ box n (high d)
    · exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast high_bound h)) z
    rw [extra_blue j m h,factor]
    have k : ((requests (rows (P d n)) (pt d n) fill b).card:ℝ) ≤ 2^d :=
      by exact_mod_cast fill_bound b
    linarith only [k]
  have e : cr b = 0 := credit_of_absent (r := rows (P d n)) filled m
  exact add_nonneg e.ge z

def spare (n : ℕ) (s : Finset (Fin d)) : Node d n :=
  ⟨red d n ∪ s.image (ordinary n),mem_union_right _ (red_iff.mpr fun _ =>
      mem_union_left _ (by simp))⟩

theorem spare_inj (n : ℕ) : Function.Injective (spare (d := d) n) := by
  intro a b h
  have e : code (spare n a) = code (spare n b) := by rw [h]
  have k (s : Finset (Fin d)) : code (spare n s) = s := by
    ext j
    simp [code,spare,ordinary]
  rwa [k,k] at e

theorem spare_credit (j : Fin d) (n : ℕ) (s : Finset (Fin d)) : 1 ≤ rest j (spare n s) := by
  let b := spare n s
  have h : b.val ∈ box n (high d) :=
    red_iff.mpr fun _ => mem_union_left _ (by simp)
  have e : requests (rows (P d n)) (pt d n) fill b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨m,f⟩ := request_iff.mp ha
    have ne : (1 : Index n) ≠ 0 := by simp [Index]
    have g := high_others (a := a) m (f.symm ▸ h) 1 ne (some j)
    rw [f] at g
    simp [b,spare,ordinary,ne.symm] at g
  have rr : cr b = 1 := by
    have z : pt d n ∈ rows (P d n) b := red_iff.mp h 0
    simp only [cr,credit,z,ite_true,e,card_empty,Nat.cast_zero,sub_zero]
  exact le_add_of_le_of_nonneg rr.ge (mul_nonneg (factor_pos d) (blue_nonneg j b))
end
end Frankl.Palette
