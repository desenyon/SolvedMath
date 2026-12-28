module
public import E.Slice

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    {r s : ℕ} (W : AddSubgroup R) {C D T U : Finset V} (A : Weights V R)

def cross (r : ℕ) (W : AddSubgroup R) (U : Finset V) (A : Weights V R) (i j : V) :=
  if i ∈ U then cell r W A j (U.erase i) else 0

theorem cross_sym (i j : V) : cross r W U A i j = cross r W U A j i := by
  simp only [cross,cell,mem_erase,erase_right_comm]
  by_cases u : i ∈ U <;> by_cases v : j ∈ U <;> by_cases e : i=j <;>
    simp_all [eq_comm]

theorem cross_self (i : V) : cross r W U A i i = 0 := by
  simp [cross,cell]

theorem cross_add (h : Disjoint C D) (c : C.card = r) (u : U ⊆ D) (w : U.card = s+2)
    {a b l : D} (t : slice r s W C D A l = slice r s W C D A a + slice r s W C D A b)
    (i : V) : cross r W U A i l = cross r W U A i a + cross r W U A i b := by
  by_cases e : i ∈ U
  · have k : U.erase i ⊆ D := (erase_subset _ _).trans u
    have p : (U.erase i).card = s+1 := by rw [card_erase_of_mem e,w];omega
    simpa only [Pi.add_apply,eval_slice,cross,e,↓reduceIte] using congrFun t (place h c k p)
  simp [cross,e]

theorem cross_null (h : Disjoint C D) (c : C.card = r) (u : U ⊆ D) (w : U.card = s+2)
    (odd : ∀ z : R ⧸ W, z+z=0 → z=0)
    {a b l : D} (t : slice r s W C D A l = slice r s W C D A a + slice r s W C D A b) :
    cross r W U A a b = 0 := by
  have z := cross_add W A h c u w t l
  rw [cross_self,cross_sym W A l a,cross_sym W A l b,
    cross_add W A h c u w t,cross_add W A h c u w t,cross_self,cross_self,
    cross_sym W A b a,zero_add,add_zero] at z
  exact odd _ z.symm

theorem avoid (h : Disjoint C D) (c : C.card = r) (u : U ⊆ D) (w : U.card = s+2)
    (odd : ∀ z : R ⧸ W, z+z=0 → z=0) (G : Finset D) (i j : D)
    (nz : cross r W U A i j ≠ 0) :
    let v := slice r s W C D A
    let S := G.image v
    ∀ z ∈ S, z+v i ∈ S → z+v j ∈ S → z+v i+v j ∈ S → False := by
  intro v S z ha hb hl hf
  obtain ⟨a,_,rfl⟩ := mem_image.mp ha
  obtain ⟨b,_,ab⟩ := mem_image.mp hb
  obtain ⟨l,_,al⟩ := mem_image.mp hl
  obtain ⟨f,_,bf⟩ := mem_image.mp hf
  rw [← ab] at bf
  have g := cross_null W A h c u w odd bf
  rw [cross_sym,cross_add W A h c u w ab,cross_sym W A j a,
    cross_null W A h c u w odd al,zero_add,cross_sym] at g
  exact nz g

theorem isolated_cell (G : Finset D) (d : s+2 ≤ D.card) (h : ¬Bad r s W D A)
    (none : ∀ i ∈ G, ∀ j ∈ G, ∀ U ⊆ D, U.card = s+2 → cross r W U A i.val j.val = 0) :
    ∃ T ⊆ D, T.card = s+1 ∧ ∃ i : D, cell r W A i T ≠ 0 ∧
      ∀ j ∈ G, cell r W A j.val T = 0 := by
  have witness (T : Finset V) (t : T ⊆ D) (ct : T.card = s)
      (nz : pm (r+2) A T ∉ W) (i : D) (e : i.val ∉ T) :
      cell r W A i (insert i.val T) ≠ 0 := by
    simp [cell,erase_insert e,tag_zero,nz]
  by_cases a : ∃ T ⊆ D, T.card = s ∧ pm (r+2) A T ∉ W ∧ ∃ i ∈ G, i.val ∉ T
  · obtain ⟨T,t,ct,nz,i,hi,e⟩ := a
    obtain ⟨j,hj,b⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert i.val T).card < D.card by rw [card_insert_of_notMem e,ct];omega)
    have ⟨ji,jt⟩ := not_or.mp (mt mem_insert.mpr b)
    refine ⟨insert j T,insert_subset_iff.mpr ⟨hj,t⟩,by rw [card_insert_of_notMem jt,ct],
      ⟨j,hj⟩,witness T t ct nz _ jt,?_⟩
    intro l hl
    have k : i.val ∉ insert j T := by simp [Ne.symm ji,e]
    have u := none i hi l hl (insert i.val (insert j T))
      (insert_subset_iff.mpr ⟨i.property,insert_subset_iff.mpr ⟨hj,t⟩⟩)
      (by rw [card_insert_of_notMem k,card_insert_of_notMem jt,ct])
    simpa only [cross,mem_insert_self,↓reduceIte,erase_insert k] using u
  unfold Bad at h
  push Not at h
  obtain ⟨T,t,ct,nz⟩ := h
  obtain ⟨j,hj,jt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < D.card by omega)
  have u := insert_subset_iff.mpr ⟨hj,t⟩
  refine ⟨insert j T,u,by rw [card_insert_of_notMem jt,ct],⟨j,hj⟩,witness T t ct nz _ jt,?_⟩
  intro l hl
  unfold cell
  split
  · rename_i b
    apply (tag_zero _ _).mpr
    by_contra w
    exact a ⟨_,(erase_subset l.val _).trans u,
      by rw [card_erase_of_mem b,card_insert_of_notMem jt,ct,Nat.add_sub_cancel],
      w,l,hl,notMem_erase _ _⟩
  exact rfl

def Isolated (r s : ℕ) (W : AddSubgroup R) (C D : Finset V) (A : Weights V R)
    (G : Finset D) :=
  ∃ I ⊆ C ∪ D, I.card = r+1 ∧ ∃ S : Places r s (C ∪ D), vec r s W (C ∪ D) A I S ≠ 0 ∧
    ∀ j ∈ G, slice r s W C D A j S = 0

theorem isolated_graph (G : Finset D) (d : s+2 ≤ D.card) (h : ¬Bad r s W D A)
    (dis : Disjoint C D) (c : C.card = r)
    (none : ∀ i ∈ G, ∀ j ∈ G, ∀ U ⊆ D, U.card = s+2 → cross r W U A i.val j.val = 0) :
    Isolated r s W C D A G := by
  obtain ⟨T,t,ct,i,nz,b⟩ := isolated_cell W A G d h none
  refine ⟨insert i.val C,extends_core _ _ _,by rw [card_insert_of_notMem (away_core dis i),c],
    place dis c t ct,?_,?_⟩
  · exact (eval_slice W A dis c t ct i).trans_ne nz
  exact fun j hj => (eval_slice W A dis c t ct j).trans (b j hj)

theorem isolated_higher (G : Finset D) (d : s+2 ≤ D.card) (h : ¬Bad r s W D A)
    (dis : Disjoint C D) (c : C.card = r) (hr : r ≠ 0) : Isolated r s W C D A G := by
  unfold Bad at h
  push Not at h
  obtain ⟨T,t,ct,nz⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  have u : T ⊆ C ∪ D := t.trans subset_union_right
  have it : i ∉ T := fun e => disjoint_left.mp dis hi (t e)
  have m : i ∈ (C ∪ D) \ T := mem_sdiff.mpr ⟨mem_union_left _ hi,it⟩
  obtain ⟨I,b,ci⟩ := exists_subset_card_eq (show r+1 ≤ (((C ∪ D) \ T).erase i).card by
    rw [card_erase_of_mem m,card_sdiff_of_subset u,ct,card_union_of_disjoint dis,c];omega)
  have k : I ⊆ (C ∪ D) \ T := b.trans (erase_subset _ _)
  have v : I ⊆ C ∪ D := k.trans sdiff_subset
  have g : Disjoint I T := disjoint_left.mpr fun _ a => (mem_sdiff.mp (k a)).2
  let S : Places r s (C ∪ D) := ⟨I ∪ T,mem_powersetCard.mpr ⟨union_subset v u,
    by rw [card_union_of_disjoint g,ci,ct,add_comm]⟩⟩
  refine ⟨I,v,ci,S,?_,?_⟩
  · change coef r W A I (I ∪ T) ≠ 0
    rw [coef,ite_eq_left subset_union_left,union_sdiff_cancel_left g,ne_eq,tag_zero]
    exact nz
  intro j hj
  change coef r W A (insert j.val C) (I ∪ T) = 0
  have w : ¬insert j.val C ⊆ I ∪ T := by
    intro l
    have a := (mem_union.mp (l (mem_insert_of_mem hi))).resolve_right it
    exact notMem_erase _ _ (b a)
  exact ite_eq_right w
