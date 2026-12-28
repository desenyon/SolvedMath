module
public import E.Base

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {V R : Type} [DecidableEq V] {r : ℕ} {x : V} {S U : Finset V}
    {P : Finset (Finset V)}

abbrev Weights (V R : Type) := Finset V → R

def Perfect (r : ℕ) (U : Finset V) (P : Finset (Finset V)) :=
  (∀ E ∈ P, E ⊆ U ∧ E.card = r) ∧
    ∀ x ∈ U, ∃! E, E ∈ P ∧ x ∈ E

omit [DecidableEq V] in
theorem Perfect.near (h : Perfect r U P) (hx : x ∉ U) {E : Finset V} (he : E ∈ P) :
    x ∉ E := fun t => hx ((h.1 E he).1 t)

theorem Perfect.enlarge (hx : x ∉ U) (hs : S ⊆ U) (c : S.card = r)
    (h : Perfect (r+1) (U \ S) P) :
    Perfect (r+1) (insert x U) (insert (insert x S) P) := by
  constructor
  · intro E he
    rcases mem_insert.mp he with eq|a
    · rw [eq]
      exact ⟨insert_subset_insert x hs,by rw [card_insert_of_notMem (mt (@hs x) hx),c]⟩
    exact ⟨(h.1 E a).1.trans (sdiff_subset.trans (subset_insert _ _)),(h.1 E a).2⟩
  intro y hy
  by_cases t : y ∈ insert x S
  · refine ⟨insert x S,⟨mem_insert_self _ _,t⟩,?_⟩
    rintro E ⟨he,ye⟩
    rcases mem_insert.mp he with e|b
    · exact e
    have u := mem_sdiff.mp ((h.1 _ b).1 ye)
    rcases mem_insert.mp t with rfl|m
    · exact (hx u.1).elim
    exact (u.2 m).elim
  have m : y ∈ U \ S := by
    simp only [mem_insert,not_or] at t
    exact mem_sdiff.mpr ⟨(mem_insert.mp hy).resolve_left t.1,t.2⟩
  obtain ⟨E,⟨he,ye⟩,uniq⟩ := h.2 _ m
  refine ⟨E,⟨mem_insert_of_mem he,ye⟩,?_⟩
  rintro A ⟨ha,ya⟩
  exact uniq _ ⟨(mem_insert.mp ha).resolve_left (fun e => t (e ▸ ya)),ya⟩

theorem Perfect.remove (hx : x ∉ U) (h : Perfect (r+1) (insert x U) P) :
    ∃ S ∈ U.powersetCard r, insert x S ∈ P ∧ Perfect (r+1) (U \ S) (P.erase (insert x S)) := by
  obtain ⟨E,⟨he,xe⟩,_⟩ := h.2 x (mem_insert_self _ _)
  have hs : E.erase x ⊆ U := by
    intro y hy
    obtain ⟨a,b⟩ := mem_erase.mp hy
    exact (mem_insert.mp ((h.1 _ he).1 b)).resolve_left a
  refine ⟨E.erase x,mem_powersetCard.mpr ⟨hs,?_⟩,?_⟩
  · rw [card_erase_of_mem xe,(h.1 E he).2,Nat.add_sub_cancel]
  rw [insert_erase xe]
  refine ⟨he,?_,?_⟩
  · intro A ha
    obtain ⟨ne,u⟩ := mem_erase.mp ha
    refine ⟨?_,(h.1 A u).2⟩
    intro y hy
    have m := (h.1 A u).1 hy
    have n : y ∉ E := fun b => ne ((h.2 y m).unique ⟨u,hy⟩ ⟨he,b⟩)
    exact mem_sdiff.mpr ⟨(mem_insert.mp m).resolve_left (fun e => n (e.symm ▸ xe)),
      fun b => n (mem_of_mem_erase b)⟩
  intro y hy
  obtain ⟨m,n⟩ := mem_sdiff.mp hy
  obtain ⟨A,⟨ha,ya⟩,t⟩ := h.2 y (mem_insert_of_mem m)
  have ne : A ≠ E := fun e => n (mem_erase.mpr ⟨fun a => hx (a ▸ m),e ▸ ya⟩)
  exact ⟨A,⟨mem_erase.mpr ⟨ne,ha⟩,ya⟩,fun _ w => t _ ⟨mem_of_mem_erase w.1,w.2⟩⟩

variable [Fintype V] [CommRing R]
def family (r : ℕ) (U : Finset V) := univ.filter (Perfect r U)

def pm (r : ℕ) (A : Weights V R) (U : Finset V) :=
  ∑ P ∈ family r U, ∏ E ∈ P, A E

omit [DecidableEq V] in
theorem in_family : P ∈ family r U ↔ Perfect r U P := by simp [family]

omit [DecidableEq V] in
theorem pm_congr {A B : Weights V R} (h : ∀ E ⊆ U, A E = B E) : pm r A U = pm r B U := by
  exact sum_congr rfl fun _ ht => prod_congr rfl fun E he => h E ((in_family.mp ht).1 E he).1

omit [DecidableEq V] in
theorem pm_empty (r : ℕ) (A : Weights V R) : pm (r+1) A ∅ = 1 := by
  have w : family (r+1) (∅ : Finset V) = {∅} := by
    ext P
    rw [in_family,mem_singleton]
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro E he
      obtain ⟨a,b⟩ := h.1 E he
      rw [subset_empty.mp a,card_empty] at b
      omega
    rintro rfl
    simp [Perfect]
  simp [pm,w]

theorem star (A : Weights V R) (hx : x ∉ U) :
    pm (r+1) A (insert x U) =
      ∑ S ∈ U.powersetCard r, A (insert x S) * pm (r+1) A (U \ S) := by
  let F (S : Finset V) := family (r+1) (U \ S)
  let f (a : (S : Finset V) × Finset (Finset V)) :=
    A (insert x a.1) * ∏ E ∈ a.2, A E
  symm
  have e : ∑ S ∈ U.powersetCard r, A (insert x S) * pm (r+1) A (U \ S) =
      ∑ a ∈ (U.powersetCard r).sigma F, f a := by
    rw [sum_sigma]
    simp only [F,f,pm,mul_sum]
  rw [e,pm]
  apply sum_bij (fun a _ => insert (insert x a.1) a.2)
  · rintro ⟨S,P⟩ ha
    obtain ⟨hs,hp⟩ := mem_sigma.mp ha
    exact in_family.mpr (Perfect.enlarge hx (mem_powersetCard.mp hs).1
      (mem_powersetCard.mp hs).2 (in_family.mp hp))
  · rintro ⟨S,P⟩ ha ⟨T,Q⟩ hb eq
    obtain ⟨hs,hp⟩ := mem_sigma.mp ha
    obtain ⟨ht,hq⟩ := mem_sigma.mp hb
    have a : S ⊆ U := (mem_powersetCard.mp hs).1
    have b : T ⊆ U := (mem_powersetCard.mp ht).1
    have p : Perfect (r+1) (U \ S) P := in_family.mp hp
    have q : Perfect (r+1) (U \ T) Q := in_family.mp hq
    change insert (insert x S) P = insert (insert x T) Q at eq
    have u : insert x S ∉ Q := fun l => q.near (x:=x)
      (fun w => hx (mem_sdiff.mp w).1) l (mem_insert_self _ _)
    have z : insert x S = insert x T :=
      (mem_insert.mp (eq ▸ mem_insert_self (insert x S) P : insert x S ∈ insert (insert x T) Q)).resolve_right u
    have k := congrArg (fun D => erase D x) z
    simp only [erase_insert (mt (@a x) hx),erase_insert (mt (@b x) hx)] at k
    subst T
    have v : insert x S ∉ P := fun l => p.near (x:=x)
      (fun w => hx (mem_sdiff.mp w).1) l (mem_insert_self _ _)
    have k := congrArg (fun D => erase D (insert x S)) eq
    simp only [erase_insert u,erase_insert v] at k
    rw [k]
  · intro P hp
    obtain ⟨S,hs,he,h⟩ := Perfect.remove hx (in_family.mp hp)
    exact ⟨⟨S,P.erase (insert x S)⟩,mem_sigma.mpr ⟨hs,in_family.mpr h⟩,insert_erase he⟩
  rintro ⟨S,P⟩ ha
  have p : Perfect (r+1) (U \ S) P := in_family.mp (mem_sigma.mp ha).2
  have u : insert x S ∉ P := fun l => p.near (x:=x)
    (fun w => hx (mem_sdiff.mp w).1) l (mem_insert_self _ _)
  exact (prod_insert u).symm
