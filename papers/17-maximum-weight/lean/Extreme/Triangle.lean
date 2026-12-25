module
public import Weight.Pad

@[expose] public section
noncomputable section
namespace Extreme
open Weight Finset
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I] {d : ℕ}

structure Scheme (V I : Type) [DecidableEq V] (d : ℕ) where
  active : I → Finset V
  test : I → Finset V
  rank : I → ℕ
  size : ∀ i, (active i).card = d
  diag : ∀ i, active i ⊆ test i
  earlier : ∀ i j, active i ⊆ test j → i = j ∨ rank i < rank j

namespace Scheme
variable (s : Scheme V I d)

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem inj : Function.Injective s.active := by
  intro i j h
  rcases s.earlier i j (h.symm ▸ s.diag j : s.active i ⊆ s.test j) with he|hi
  · exact he
  rcases s.earlier j i (h ▸ s.diag i : s.active j ⊆ s.test i) with he|hj
  · exact he.symm
  omega

def inactive := mons V d \ univ.image s.active

omit [DecidableEq I] in
theorem hide (i : I) (x : V → Bool) (hx : x ∈ s.inactive.image pt) :
    mon (s.active i) x = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
  rw [mon_pt,ite_eq_right]
  intro h
  have he := eq_of_subset_of_card_le h ((mem_mons _).mp h1 |>.trans (s.size i).ge)
  exact h2 (mem_image.mpr ⟨i,mem_univ _,he⟩)

def sample (a : Finset I) := s.inactive.image pt ∪ a.image (fun i => pt (s.test i))

theorem free (a : Finset I) :
    Free (Poly V d) (s.sample a) ∧ (s.sample a).card = s.inactive.card + a.card := by
  induction a using strongInductionOn with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with rfl | ha
    · simp only [sample,image_empty,union_empty,card_empty,add_zero]
      exact ⟨free_points sdiff_subset,card_image_of_injective _ pt_inj⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image a s.rank ha
    obtain ⟨hf,hc⟩ := ih (a.erase i) (erase_ssubset hi)
    have hz (x) (hx : x ∈ s.sample (a.erase i)) : mon (s.active i) x = 0 := by
      rcases mem_union.mp hx with h|h
      · exact s.hide i _ h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rw [mon_pt,ite_eq_right]
      intro h
      exact (s.earlier i j h).elim (fun he => hne he.symm) (not_lt_of_ge (hmax j hj))
    have hd : mon (s.active i) (pt (s.test i)) ≠ 0 := by simp [mon_pt,s.diag]
    have he : s.sample a = insert (pt (s.test i)) (s.sample (a.erase i)) := by
      unfold sample
      rw [← union_insert,← image_insert (f:=fun j => pt (s.test j)),insert_erase hi]
    rw [he,card_insert_of_notMem (fun h => hd (hz _ h)),hc]
    exact ⟨hf.add_sample (mon_mem (s.size i).le) hz hd,by
      have := card_erase_add_one hi
      omega⟩

theorem spike {q : (V → Bool) → ℝ} (hq : q ∈ Poly V d)
    (hz : ∀ y ∈ s.inactive.image pt, q y = 0)
    (i : I) (h1 : q (pt (s.test i)) = 1)
    (h0 : ∀ j, j ≠ i → q (pt (s.test j)) = 0)
    (x : V → Bool) (L : ℝ) (hl : L ≤ |q x|) :
    Amplifies (Poly V d) (Fintype.card (Idx V d)) L := by
  obtain ⟨hf,hc⟩ := s.free univ
  have hsub : univ.image s.active ⊆ mons V d := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (mem_mons _).mpr (s.size _).le
  refine ⟨_,pt (s.test i),x,q,?_,hf,?_,hq,h1,?_,hl⟩
  · rw [hc,Fintype.card_coe,← card_image_of_injective univ s.inj]
    exact card_sdiff_add_card_eq_card hsub
  · exact mem_union_right _ (mem_image_of_mem (fun j => pt (s.test j)) (mem_univ i))
  intro y hy hn
  rcases mem_union.mp hy with h|h
  · exact hz _ h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact h0 _ (by rintro rfl;contradiction)

end Scheme
end Extreme
