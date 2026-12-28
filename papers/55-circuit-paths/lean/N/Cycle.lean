module
public import N.Bound

@[expose] public section
noncomputable section
namespace Block
open Set
variable {n k : ℕ}

def tick : E n → Fin (2*n)
  | .inl i => ⟨2*i.val,by omega⟩
  | .inr i => ⟨2*i.val+1,by omega⟩

def clock (n : ℕ) : E n ≃ Fin (2*n) :=
  Equiv.ofBijective tick (by
    constructor
    · rintro (i|i) (j|j) e <;> simp [tick,Fin.ext_iff] at e ⊢ <;> omega
    intro j
    let i : Fin n := ⟨j.val/2,by omega⟩
    by_cases h : j.val % 2 = 0
    · exact ⟨.inl i,by simp [tick,i,Fin.ext_iff]; omega⟩
    exact ⟨.inr i,by simp [tick,i,Fin.ext_iff]; omega⟩)

def select (h : n = 4*k) (a : Tags k) : Fin n :=
  ⟨4*a.2.val + (if a.1 then 2 else 0),by split <;> omega⟩

def stripe (h : n = 4*k) : Layout n k 2 where
  col := ⟨select h,by
    rintro ⟨s,i⟩ ⟨t,j⟩ e
    cases s <;> cases t <;> simp [select,Fin.ext_iff] at e ⊢ <;> omega⟩
  row := ⟨fun p => ⟨(select h p.1).val + p.2.val,by
      unfold select
      split <;> simp only <;> omega⟩,by
    rintro ⟨⟨s,i⟩,a⟩ ⟨⟨t,j⟩,b⟩ e
    cases s <;> cases t <;> simp [select,Fin.ext_iff] at e ⊢ <;> omega⟩

def nextTo (a b : Fin (2*n)) :=
  a.val + 1 = b.val ∨ (a.val+1 = 2*n ∧ b.val = 0)

def clear (f : E n ≃ Fin (2*n)) (S : Set (E n)) :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ nextTo (f a) (f b)

variable (h : n = 4*k) (f : E n ≃ Fin (2*n))

def arrange := (clock n).trans f.symm

theorem ev (i : Fin n) : (f (first (arrange f) i)).val = 2*i.val := by
  simp [first,arrange,clock,tick]

theorem od (i : Fin n) : (f (second (arrange f) i)).val = 2*i.val+1 := by
  simp [second,arrange,clock,tick]

theorem even_clear : clear f (range (first (arrange f))) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [nextTo,ev,ev]
  omega

theorem room (p : Pair k) (s : Bool) :
    (pos (stripe h) p s).val+1 < n := by
  change (select h (pick p s)).val+1 < n
  cases s <;> simp [pick,select] <;> omega

theorem nonneighbor (p : Pair k) (s : Bool) (j : Fin n)
    (g : j ∉ range (marked (stripe h) p)) :
    j.val ≠ (pos (stripe h) p s).val ∧ j.val ≠ (pos (stripe h) p s).val + 1 := by
  constructor
  · intro a
    exact g ⟨(s,0),Fin.ext a.symm⟩
  intro a
  exact g ⟨(s,1),Fin.ext a.symm⟩

theorem trials_clear (p : Pair k) : clear f (trial (stripe h) (arrange f) p) := by
  have cases' (x) (g : x ∈ trial (stripe h) (arrange f) p) :
      (∃ s, second (arrange f) (pos (stripe h) p s) = x) ∨
      (∃ i, i ∉ range (marked (stripe h) p) ∧ first (arrange f) i = x) := by
    rcases g with rfl|rfl|g
    · exact .inl ⟨true,rfl⟩
    · exact .inl ⟨false,rfl⟩
    exact .inr g
  intro a ha b hb
  rcases cases' a ha with ⟨s,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases cases' b hb with ⟨t,rfl⟩|⟨j,hj,rfl⟩ <;> simp only [nextTo,ev,od]
  · omega
  · have y := nonneighbor h p s j hj
    have z := room h p s
    omega
  · have y := nonneighbor h p t i hi
    omega
  omega
