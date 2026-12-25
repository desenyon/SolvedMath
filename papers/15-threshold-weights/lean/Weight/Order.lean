module

public import Weight.Block

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] {k : G → ℕ} {d h : ℕ}

structure Stage (k : G → ℕ) (d h : ℕ) where
  w : Block k d 0
  a : Block k d h
  b : Block k d h
  wa : w.support ≠ a.support
  wb : w.support ≠ b.support
  ab : a.support ≠ b.support

namespace Stage
variable (C : Stage k d h)
def Own (s : Finset G) := s = C.w.support ∨ s = C.a.support ∨ s = C.b.support

def line (l : List (Freq d h)) :=
  C.w.pack (fun _ => ∅) :: l.flatMap fun x => [C.a.pack x, C.b.pack x]

theorem member {l : List (Freq d h)} {t : Mode k} (ht : t ∈ C.line l) :
    Valid d t ∧ C.Own (groups t) := by
  simp only [line,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|⟨x,_,rfl|rfl⟩
  · exact ⟨C.w.valid _,Or.inl (C.w.groups_pack _)⟩
  · exact ⟨C.a.valid _,Or.inr (Or.inl (C.a.groups_pack _))⟩
  · exact ⟨C.b.valid _,Or.inr (Or.inr (C.b.groups_pack _))⟩

theorem cover {l : List (Freq d h)} (hl : ∀ x, x ∈ l) {t : Mode k} (ht : Simple t)
    (ho : C.Own (groups t)) : t ∈ C.line l := by
  rcases ho with hw|ha|hb
  · obtain ⟨x,rfl⟩ := C.w.lift hw ht
    have he : x = (fun _ => ∅) := by
      funext i
      exact Subsingleton.elim _ _
    rw [he]
    exact List.mem_cons_self
  · obtain ⟨x,rfl⟩ := C.a.lift ha ht
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hl x,by simp⟩)
  · obtain ⟨x,rfl⟩ := C.b.lift hb ht
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hl x,by simp⟩)

theorem order {l : List (Freq d h)}
    (hl : l.Pairwise (fun x y => x ≠ y ∧ mass x ≤ mass y)) :
    (C.line l).Pairwise (fun p t => ¬Below t p) := by
  rw [line,List.pairwise_cons,List.pairwise_flatMap]
  refine ⟨?_,?_,hl.imp ?_⟩
  · intro t ht hh
    obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp ht
    have he := hh.1.symm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact C.wa (by simpa using he)
    · exact C.wb (by simpa using he)
  · intro x _
    apply List.pairwise_cons.mpr
    refine ⟨?_,by simp⟩
    intro t ht he
    simp at ht
    subst t
    exact C.ab (by simpa using he.1.symm)
  · intro x y he p hp t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ht
    rcases hp with rfl|rfl <;> rcases ht with rfl|rfl
    · exact C.a.pack_order he.1 he.2
    · exact fun hh => C.ab (by simpa using hh.1.symm)
    · exact fun hh => C.ab (by simpa using hh.1)
    · exact C.b.pack_order he.1 he.2

theorem chain (E : Finset G → Finset G → Prop)
    (hw : E C.w.support C.a.support) (ha : E C.a.support C.b.support)
    (hb : E C.b.support C.a.support) (l : List (Freq d h)) :
    (C.line l).IsChain (fun p t => E (groups p) (groups t)) := by
  suffices ∀ (p : Mode k), E (groups p) C.a.support →
      (p :: l.flatMap (fun x => [C.a.pack x,C.b.pack x])).IsChain
        (fun p t => E (groups p) (groups t)) by
    apply this
    simpa using hw
  induction l with
  | nil => simp
  | cons x l ih =>
    intro p hp
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.isChain_cons_cons,
      Block.groups_pack]
    exact ⟨hp,ha,ih _ (by simpa using hb)⟩
end Stage
end Weight
