module
public import Spine.Extension

@[expose] public section
namespace Spine
open Finset Fintype
variable {C : Type} [DecidableEq C] [Inhabited C] {d : ℕ}

theorem canonical (L : Fin d → Finset C) (h : ∀ i, d ≤ #(L i))
    (h0 : ∀ i : Fin d, i.val=0 → d < #(L i)) :
    ∃ S : Family C d, deficient S ∧ #S = threshold d ∧ ∀ x ∈ S, ∀ i, x i ∈ L i := by
  induction d with
  | zero =>
    refine ⟨{fun _ => default},?_,?_,?_⟩
    · simp [deficient,mass]
    · simp [threshold]
    · intro x hx i; exact Fin.elim0 i
  | succ d ih =>
    choose Q hq hn using fun i => exists_subset_card_eq (h i)
    obtain ⟨a,ha,he⟩ := (ssubset_iff_of_subset (hq 0)).mp
      (ssubset_of_ne_of_subset (by intro e; have := hn 0; rw [e] at this; have := h0 0 rfl; omega) (hq 0))
    obtain ⟨S,hs,hl,ht⟩ := ih (fun i => Q i.succ) (fun i => (hn _).ge.trans' (by omega))
      (fun i _ => (hn _).ge.trans_lt' (by omega))
    obtain ⟨g,g'⟩ := grow Q hn a he hs hl ht
    refine ⟨_,g,g',?_⟩
    intro x hx i
    rcases mem_union.mp hx with e|e
    · exact hq i (mem_piFinset.mp e i)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa using hq _ (ht y hy j)

def separate (L : Fin d → Finset C) :=
  ∀ i j, ∀ c ∈ L i, c ∈ L j → i=j

omit [DecidableEq C] [Inhabited C] in
theorem separate_inj {L : Fin d → Finset C} (hl : separate L) {x : Fin d → C}
    (hx : ∀ i, x i ∈ L i) : Function.Injective x := by
  intro i j h
  exact hl i j (x i) (hx i) (by rw [h]; exact hx j)

theorem witness (L : Fin (d+1) → Finset C) (hL : ∀ i, #(L i)=d+1) (hSep : separate L)
    (a : C) (ha : a ∉ L 0) (ha' : ∀ i : Fin d, i.val=0 → a ∉ L i.succ) :
    ∃ S : Family C (d+1), deficient S ∧ proper S ∧ #S = threshold (d+1) ∧
        used S ⊆ insert a (univ.biUnion L) := by
  let Q : Fin d → Finset C := fun i => (L i.succ).erase a
  have h : ∀ i, d ≤ #(Q i) := by
    intro i
    unfold Q
    by_cases g : a ∈ L i.succ
    · rw [card_erase_of_mem g,hL,Nat.add_sub_cancel]
    · rw [erase_eq_of_notMem g,hL]; omega
  have h0 : ∀ i : Fin d, i.val=0 → d < #(Q i) := by
    intro i hi
    unfold Q
    rw [erase_eq_of_notMem (ha' i hi),hL]; omega
  obtain ⟨S,hs,hn,ht⟩ := canonical Q h h0
  have htail : ∀ x ∈ S, ∀ i, x i ∈ L i.succ :=
    fun x hx i => (mem_erase.mp (ht x hx i)).2
  obtain ⟨g,g'⟩ := grow L hL a ha hs hn htail
  refine ⟨_,g,?_,g',?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact separate_inj hSep (mem_piFinset.mp h)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases with
    | zero => first | rfl | next l => exact False.elim ((mem_erase.mp (ht y hy l)).1 (by simpa using hij))
    | succ j =>
      first
      | exact False.elim ((mem_erase.mp (ht y hy j)).1 (by simpa using hij.symm))
      | next i =>
        simp only [front_succ] at hij
        exact hSep _ _ (y i) (htail y hy i) (by rw [hij]; exact htail y hy j)
  · intro c hc
    obtain ⟨i,hci⟩ := used_mem.mp hc
    obtain ⟨x,hx,rfl⟩ := color_iff.mp hci
    rcases mem_union.mp hx with e|e
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_piFinset.mp e i⟩)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [front_succ]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i.succ,mem_univ _,htail y hy i⟩)
