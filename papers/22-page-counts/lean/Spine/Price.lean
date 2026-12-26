module
public import Spine.Canonical
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Spine
open Finset
variable {C : Type} [DecidableEq C] [Inhabited C] [Fintype C] {d k : ℕ}

omit [Inhabited C] [Fintype C] in
theorem spare (L : Fin (d+1) → Finset C) (hl : ∀ i, #(L i)=d+1)
    (a : C)
    (hg : d+1 > 2 → a ∈ univ.biUnion L) :
    #(insert a (univ.biUnion L)) ≤ if d+1 ≤ 2 then (d+1)^2+1 else (d+1)^2 := by
  have hb : #(univ.biUnion L) ≤ (d+1)^2 := by
    apply card_biUnion_le.trans
    simp_rw [hl]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sq]
  split
  · exact (card_insert_le ..).trans (Nat.add_le_add_right hb _)
  · rw [insert_eq_of_mem (hg (by omega))]
    exact hb

theorem cost_attained (hk : 0 < k) (hq : price k < Fintype.card C) :
    ∃ S : Family C k, deficient S ∧ proper S ∧ expense S ≤ price k := by
  cases k with
  | zero => omega
  | succ d =>
    have hq' : (d+1)^2 < Fintype.card C := by
      unfold price at hq; split at hq <;> omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d+1) × Fin (d+1)) ≤ Fintype.card C by
        rw [Fintype.card_prod,Fintype.card_fin,← sq]; exact hq'.le)
    let L := fun i => univ.image (fun j => f (i,j))
    have hl : ∀ i, #(L i) = d+1 := by
      intro i
      unfold L
      rw [card_image_of_injective,card_univ,Fintype.card_fin]
      intro x y h
      exact congrArg Prod.snd (f.injective h)
    have hs : separate L := by
      intro i j c hi hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,he⟩ := mem_image.mp hj
      exact congrArg Prod.fst (f.injective he.symm)
    obtain ⟨a,ha,ha',hg⟩ : ∃ a : C, a ∉ L 0 ∧
        (∀ i : Fin d, i.val=0 → a ∉ L i.succ) ∧ (d+1 > 2 → a ∈ univ.biUnion L) := by
      by_cases hd : 2 < d+1
      · let j : Fin (d+1) := ⟨2,hd⟩
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(L j) by rw [hl]; omega)
        refine ⟨a,?_,?_,fun _ => mem_biUnion.mpr ⟨j,mem_univ _,ha⟩⟩
        · intro h
          have := congrArg Fin.val (hs _ _ a ha h)
          simp [j] at this
        · intro i hi h
          have := congrArg Fin.val (hs _ _ a ha h)
          simp [j,hi] at this
      · have hb : #(univ.biUnion L) ≤ (d+1)^2 := by
          apply card_biUnion_le.trans
          simp_rw [hl]
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sq]
        obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
          (hb.trans_lt (hq'.trans_eq (card_univ (α:=C)).symm))
        have hn : ∀ i, a ∉ L i := fun i h => ha (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
        exact ⟨a,hn _,fun i _ => hn _,by omega⟩
    obtain ⟨S,hS,hp,he,hu⟩ := witness L hl hs a ha ha'
    refine ⟨S,hS,hp,?_⟩
    unfold expense price
    rw [he]
    exact Nat.add_le_add_left ((card_le_card hu).trans (spare L hl a hg)) _
