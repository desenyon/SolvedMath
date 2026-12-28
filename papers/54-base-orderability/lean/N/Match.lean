module
public import N.Bits

@[expose] public section
namespace DM
open Set

def Matching (P : Set Pt → Prop) (X Y : Set Pt) : Prop :=
  ∃ R : Pt → Pt → Prop,
    (∀ i, i ∈ X \ Y ↔ ∃ j, R i j) ∧
    (∀ j, j ∈ Y \ X ↔ ∃ i, R i j) ∧
    (∀ i j k, R i j → R i k → j = k) ∧
    (∀ i j k, R i k → R j k → i = j) ∧
    ∀ i j, R i j → P (replaceOne X i j) ∧ P (replaceOne Y j i)

theorem Matching.flip {P X Y} (h : Matching P X Y) : Matching P Y X := by
  obtain ⟨R,a,b,c,d,e⟩ := h
  exact ⟨fun i j => R j i,b,a,fun i j k => d j k i,fun i j k => c k i j,
    fun i j h => (e j i h).symm⟩

def Order (P : Set Pt → Prop) :=
  ∀ X Y, P X → P Y → ∃ f : Pt → Pt, BijOn f (X \ Y) (Y \ X) ∧
    ∀ i ∈ X \ Y, P (replaceOne X i (f i)) ∧ P (replaceOne Y (f i) i)

theorem order_of_match {P} (h : ∀ X Y, P X → P Y → Matching P X Y) : Order P := by
  intro X Y x y
  obtain ⟨R,a,b,c,d,e⟩ := h X Y x y
  have hh : ∀ i, i ∈ X \ Y → ∃ j, R i j := fun i => (a i).mp
  choose! f hf using hh
  refine ⟨f,⟨fun i hi => (b _).mpr ⟨i,hf i hi⟩,?_,?_⟩,fun i hi => e i _ (hf i hi)⟩
  · intro i hi j hj he
    exact d i j _ (hf i hi) (he.symm ▸ hf j hj)
  intro j hj
  obtain ⟨i,hi⟩ := (b j).mp hj
  have g := (a i).mpr ⟨j,hi⟩
  exact ⟨i,g,c i _ _ (hf i g) hi⟩

theorem components {w x} (h : check x w = true) (i : Pt) :
    (((hot i).testBit x = x.testBit i.val ∧
    scan (w i) vertices (if x.testBit i.val then (book ^^^ hot i) &&& (2^x-1) else 0) = true) ∧
    scan (fun j => w j i) vertices (if x.testBit i.val then 0 else hot i &&& (2^x-1)) = true) ∧
    ∀ j ∈ vertices, edge x i j (w i j) = true := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  exact h i (mem_vertices i)

theorem ordered_matching {x y w v} (hy : book.testBit y = true)
    (hxw : check x w = true) (hyv : check y v = true) (lt : y < x) :
    Matching Family (decode x) (decode y) := by
  have row (i) := scan_sound (components hxw i).1.1.2 y
  have col (j) := scan_sound (components hxw j).1.2 y
  have a (i : Pt) : i ∈ decode x \ decode y ↔ ∃ j, (w i j).testBit y = true := by
    have r := (row i).1
    simp only [mem_vertices,true_and] at r
    rw [←r]
    cases u : x.testBit i.val <;> cases t : y.testBit i.val <;>
      simp [decode,u,lt,hy,(components hyv i).1.1.1,t]
  have b (j : Pt) : j ∈ decode y \ decode x ↔ ∃ i, (w i j).testBit y = true := by
    have r := (col j).1
    simp only [mem_vertices,true_and] at r
    rw [←r]
    cases u : x.testBit j.val <;> cases t : y.testBit j.val <;>
      simp [decode,u,lt,(components hyv j).1.1.1,t]
  exact ⟨fun i j => (w i j).testBit y = true,a,b,
    fun i j k => (row i).2 j (mem_vertices j) k (mem_vertices k),
    fun i j k => (col k).2 i (mem_vertices i) j (mem_vertices j),
    fun i j p => edge_sound ((components hxw i).2 j (mem_vertices j)) p
      ((a i).mpr ⟨j,p⟩) ((b j).mpr ⟨i,p⟩)⟩
