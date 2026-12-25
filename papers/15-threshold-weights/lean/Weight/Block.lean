module

public import Weight.Polynomial

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] {k : G → ℕ} {d h : ℕ}

theorem sorted_exists {I : Type} [Fintype I] (r : I → ℕ) :
    ∃ l : List I, (∀ i, i ∈ l) ∧ l.Pairwise (fun a b => a ≠ b ∧ r a ≤ r b) := by
  classical
  suffices ∀ s : Finset I, ∃ l : List I, (∀ i, i ∈ l ↔ i ∈ s) ∧
      l.Pairwise (fun a b => a ≠ b ∧ r a ≤ r b) by simpa using this univ
  intro s
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨[],by simp,by simp⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image s r hn
    obtain ⟨l,hl,hp⟩ := ih _ (erase_ssubset hx)
    refine ⟨x::l,?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro i
      rw [List.mem_cons,hl,mem_erase]
      by_cases hi : i = x <;> simp [hi,hx]
    · intro i hi
      obtain ⟨hne,hin⟩ := mem_erase.mp ((hl i).mp hi)
      exact ⟨hne.symm,hm i hin⟩

abbrev Freq (d h : ℕ) := Fin d → Finset (Fin h)

def mass (a : Freq d h) : ℕ := ∑ i, (a i).card

structure Block (k : G → ℕ) (d h : ℕ) where
  idx : Fin d ↪ G
  width : ∀ i, k (idx i) = h

namespace Block
def support (B : Block k d h) : Finset G := univ.image B.idx

def cast (B : Block k d h) (i : Fin d) : Fin h ≃ Fin (k (B.idx i)) :=
  finCongr (B.width i).symm

def pack (B : Block k d h) (a : Freq d h) : Mode k :=
  univ.image fun i => Sigma.mk (B.idx i) ((a i).map (B.cast i).toEmbedding)

variable (B : Block k d h) (a : Freq d h)

@[simp] theorem groups_pack : groups (B.pack a) = B.support := by
  simp [pack,groups,Finset.image_image,support, Function.comp_def]

theorem valid : Valid d (B.pack a) := by
  constructor
  · intro v hv w hw he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [show i = j from B.idx.injective he]
  · rw [groups_pack,support,card_image_of_injective _ B.idx.injective,card_univ,Fintype.card_fin]

theorem label_pack (i : Fin d) :
    label (B.pack a) (B.idx i) = (a i).map (B.cast i).toEmbedding :=
  label_eq (B.valid a).1 (mem_image_of_mem _ (mem_univ i))

theorem lift {t : Mode k} (he : groups t = B.support) (ht : Simple t) :
    ∃ a, t = B.pack a := by
  let f := fun i => (label t (B.idx i)).map (B.cast i).symm.toEmbedding
  refine ⟨f,mode_eq ht (B.valid f).1 (by rw [he,groups_pack]) ?_⟩
  intro g hg
  rw [he] at hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  rw [label_pack]
  simp [f,map_map]

theorem pack_order {a b : Freq d h} (hne : a ≠ b) (hle : mass a ≤ mass b) :
    ¬ Below (B.pack b) (B.pack a) := by
  intro hh
  have hs (i : Fin d) : b i ⊆ a i := by
    have hm := hh.2 (B.idx i) (by rw [groups_pack]; exact mem_image_of_mem _ (mem_univ i))
    rwa [label_pack,label_pack,map_subset_map] at hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h : mass b < mass a :=
    sum_lt_sum (fun j _ => card_le_card (hs j))
      ⟨i,mem_univ _,card_lt_card ⟨hs i, fun he => hi (Subset.antisymm he (hs i))⟩⟩
  exact h.not_ge hle

theorem log_gain :
    Real.log (gain d (B.pack a)) = (mass a - (d:ℝ)) * Real.log 2 := by
  have ht : (∑ g ∈ groups (B.pack a), (k g - (label (B.pack a) g).card)) + mass a =
      ∑ g ∈ groups (B.pack a), k g := by
    rw [groups_pack,support,sum_image B.idx.injective.injOn,sum_image B.idx.injective.injOn,
      mass,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [label_pack,card_map,B.width,Nat.sub_add_cancel (by simpa using card_le_univ (a i))]
  unfold gain volume pivot
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    ← ht,Real.log_pow, Real.log_pow,Real.log_pow,Nat.cast_add]
  ring

end Block
end Weight
