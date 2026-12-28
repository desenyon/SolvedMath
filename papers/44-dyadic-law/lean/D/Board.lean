module
public import D.Base

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
open scoped Classical

variable {I J : Type}
abbrev Ed (I J : Type) := Finset (I × J)

structure Fits (A : M I J) (S : Finset I) (T : Finset J) (R : Ed I J) : Prop where
  allow : ∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ T ∧ A p.1 p.2 = 1
  row : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p = q
  col : ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q

variable {A : M I J} {S : Finset I} {T : Finset J} {R : Ed I J} {i : I} {j : J}

theorem Fits.restrict {U : Finset I} {W : Finset J} (h : Fits A S T R)
    (a : S ⊆ U) (b : T ⊆ W) : Fits A U W R := by
  refine ⟨?_,h.row,h.col⟩
  intro p hp
  obtain ⟨s,t,e⟩ := h.allow p hp
  exact ⟨a s,b t,e⟩

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem Fits.bound (h : Fits A S T R) : #R ≤ #T := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun p hp => (h.allow p hp).2.1
  · exact fun a ha b hb => h.col a ha b hb

omit [DecidableEq J] in
theorem Fits.avoid (h : Fits A S T R) :
    Fits A (S.erase i) T R ↔ ∀ p ∈ R, p.1 ≠ i := by
  constructor
  · exact fun g p hp => (mem_erase.mp (g.allow p hp).1).1
  intro e
  refine ⟨?_,h.row,h.col⟩
  intro p hp
  obtain ⟨s,t⟩ := h.allow p hp
  exact ⟨mem_erase.mpr ⟨e p hp,s⟩,t⟩

theorem Fits.remove (h : Fits A S T R) (p : I × J) (hp : p ∈ R) :
    Fits A (S.erase p.1) (T.erase p.2) (R.erase p) := by
  constructor
  · intro q hq
    obtain ⟨e,m⟩ := mem_erase.mp hq
    obtain ⟨a,b,c⟩ := h.allow q m
    exact ⟨mem_erase.mpr ⟨fun g => e (h.row q m p hp g),a⟩,
      mem_erase.mpr ⟨fun g => e (h.col q m p hp g),b⟩,c⟩
  · exact fun x a y b => h.row x (mem_of_mem_erase a) y (mem_of_mem_erase b)
  · exact fun x a y b => h.col x (mem_of_mem_erase a) y (mem_of_mem_erase b)

theorem Fits.no (h : Fits A (S.erase i) (T.erase j) R) : (i,j) ∉ R :=
  fun hp => (mem_erase.mp (h.allow _ hp).1).1 rfl

theorem Fits.add (h : Fits A (S.erase i) (T.erase j) R)
    (hi : i ∈ S) (hj : j ∈ T) (he : A i j = 1) : Fits A S T (insert (i,j) R) := by
  have g := h.restrict (erase_subset _ _) (erase_subset _ _)
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | e
    · exact ⟨hi,hj,he⟩
    exact g.allow _ e
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | a <;> rcases mem_insert.mp hq with rfl | b
    · rfl
    · exact ((mem_erase.mp (h.allow _ b).1).1 e.symm).elim
    · exact ((mem_erase.mp (h.allow _ a).1).1 e).elim
    exact h.row p a q b e
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | a <;> rcases mem_insert.mp hq with rfl | b
    · rfl
    · exact ((mem_erase.mp (h.allow _ b).2.1).1 e.symm).elim
    · exact ((mem_erase.mp (h.allow _ a).2.1).1 e).elim
    exact h.col p a q b e

def rev (R : Ed I J) := R.image Prod.swap

theorem rev_rev (R : Ed I J) : rev (rev R) = R := by
  simp [rev,image_image,Function.comp_def]

theorem Fits.rev (h : Fits A S T R) : Fits Aᵀ T S (Dyadic.rev R) := by
  constructor
  · intro p hp
    obtain ⟨x,m,rfl⟩ := mem_image.mp hp
    obtain ⟨a,b,c⟩ := h.allow _ m
    exact ⟨b,a,c⟩
  · intro p hp q hq
    obtain ⟨x,m,rfl⟩ := mem_image.mp hp
    obtain ⟨y,n,rfl⟩ := mem_image.mp hq
    exact fun e => congrArg Prod.swap (h.col x m y n e)
  · intro p hp q hq
    obtain ⟨x,m,rfl⟩ := mem_image.mp hp
    obtain ⟨y,n,rfl⟩ := mem_image.mp hq
    exact fun e => congrArg Prod.swap (h.row x m y n e)

variable [Fintype I] [Fintype J] {l : ℕ}

def pool (A : M I J) (S : Finset I) (T : Finset J) (l : ℕ) :=
  univ.filter fun R => Fits A S T R ∧ #R=l

omit [DecidableEq I] [DecidableEq J] in
theorem in_pool : R ∈ pool A S T l ↔ Fits A S T R ∧ #R=l := by simp [pool]

def parity (A : M I J) (S : Finset I) (T : Finset J) (l : ℕ) : F :=
  #(pool A S T l)

omit [DecidableEq I] [DecidableEq J] in
theorem parity_zero (A : M I J) (S : Finset I) (T : Finset J) :
    parity A S T 0 = 1 := by
  have e : pool A S T 0 = {∅} := by
    ext R
    simp only [in_pool,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun eq => by subst R; exact ⟨⟨by simp,by simp,by simp⟩,rfl⟩⟩
  simp [parity,e]

theorem parity_swap (A : M I J) (S : Finset I) (T : Finset J) (l : ℕ) :
    parity A S T l = parity Aᵀ T S l := by
  have f {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (B : M U W) (X : Finset U) (Y : Finset W) :
      #(pool B X Y l) ≤ #(pool Bᵀ Y X l) := by
    apply card_le_card_of_injOn rev
    · intro R hR
      obtain ⟨g,h⟩ := in_pool.mp hR
      exact in_pool.mpr ⟨g.rev,by rw [rev,card_image_of_injective _ Prod.swap_injective,h]⟩
    · exact (Function.LeftInverse.injective (f:=rev) (g:=rev) rev_rev).injOn
  exact congrArg Nat.cast ((f A S T).antisymm (f Aᵀ T S))
