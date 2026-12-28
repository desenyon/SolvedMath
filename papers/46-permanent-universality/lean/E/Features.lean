module
public import E.Product

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}
abbrev Row (n m : ℕ) := Fin m ↪ Fin n

def basisAt (i : Fin n) : V F n := fun j => if i = j then 1 else 0

def out (A : Arr F n m) (x : V F n) (r : Row n (m+1)) := minor (add x A) r
def feat (A : Arr F n m) (i : Fin n) := out A (basisAt i)

theorem out_bad (A : Arr F n m) (x : V F n) : out A x = 0 ↔ Bad (add x A) :=
  ⟨fun h r hr => congrFun h (⟨r,hr⟩ : Row n (m+1)), fun h => funext fun r => h r r.injective⟩

theorem minor_rows (A : Arr F n m) (r : Fin m → Fin n) (e : Perm (Fin m)) :
    minor A (fun i => r (e i)) = minor A r :=
  pm_rows (fun j i => A j (r i)) e

theorem basis_hit (A : Arr F n m) {r : Fin (m+1) → Fin n} (h : Injective r)
    (i : Fin (m+1)) : minor (add (basisAt (r i)) A) r = minor A (cut i r) := by
  rw [expand,sum_eq_single_of_mem i (mem_univ _)]
  · simp [basisAt]
  intro j _ hj
  simp [basisAt,Ne.symm (h.ne hj)]

theorem basis_miss (A : Arr F n m) {r : Fin (m+1) → Fin n} {i : Fin n}
    (h : ∀ j, i ≠ r j) : minor (add (basisAt i) A) r = 0 := by
  simp [expand,basisAt,h]

theorem basis_head (A : Arr F n m) {r : Fin m → Fin n} {i : Fin n}
    (h : ∀ j, i ≠ r j) : minor (add (basisAt i) A) (add i r) = minor A r := by
  rw [expand,Fin.sum_univ_succ,cut_zero]
  simp [basisAt,h]

theorem outside {m n : ℕ} (h : m < n) (r : Fin m → Fin n) :
    ∃ i, ∀ j, i ≠ r j := by
  by_contra! g
  have a := Fintype.card_le_of_surjective r (fun i => by
    obtain ⟨j,hj⟩ := g i
    exact ⟨j,hj.symm⟩)
  simp only [Fintype.card_fin] at a
  omega

theorem active {A : Arr F n m} (h : ¬Bad A) (d : m < n) :
    ∃ i r, feat A i r ≠ 0 := by
  unfold Bad at h
  push Not at h
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨i,hi⟩ := outside d r
  exact ⟨i,⟨add i r,add_inj hr hi⟩,fun g => t ((basis_head A hi).symm.trans g)⟩

theorem minor_update (A : Arr F n m) (x : V F n) (i : Fin n) (a b : F)
    (r : Fin (m+1) → Fin n) :
    minor (add (update x i (a+b)) A) r =
      minor (add (update x i a) A) r + b * minor (add (basisAt i) A) r := by
  rw [← sub_eq_iff_eq_add',← minor_sub,expand,expand,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : i = r j
  · simp [basisAt,← h]
  simp [basisAt,h,update_of_ne (Ne.symm h)]

theorem out_update (A : Arr F n m) (x : V F n) (i : Fin n) (a b : F) :
    out A (update x i (a+b)) = out A (update x i a) + b • feat A i :=
  funext fun r => minor_update A x i a b r

def block (A : Arr F n m) (r : Row n (m+2)) (i j : Fin n) :=
  minor (add (basisAt i) (add (basisAt j) A)) r

theorem block_comm (A : Arr F n m) (r : Row n (m+2)) (i j : Fin n) :
    block A r i j = block A r j i := minor_flip A _ _ _

theorem block_diag (A : Arr F n m) (r : Row n (m+2)) (i : Fin n) :
    block A r i i = 0 := by
  unfold block
  by_cases h : ∃ j, i = r j
  · obtain ⟨j,rfl⟩ := h
    rw [basis_hit _ r.injective]
    exact basis_miss A fun l => r.injective.ne (skipAt_ne j l).symm
  exact basis_miss _ (fun j h' => h ⟨j,h'⟩)

theorem block_add (A : Arr F n m) (r : Row n (m+2)) {a b c : Fin n}
    (h : feat A c = feat A a + feat A b) (i : Fin n) :
    block A r i c = block A r i a + block A r i b := by
  unfold block
  by_cases u : ∃ j, i = r j
  · obtain ⟨j,rfl⟩ := u
    simp only [basis_hit _ r.injective]
    exact congrFun h (⟨cut j r,cut_inj r.injective j⟩ : Row n (m+1))
  simp only [basis_miss _ (show ∀ j, i ≠ r j from fun j hj => u ⟨j,hj⟩),_root_.add_zero]

theorem null_sum (odd : (2:F) ≠ 0) (A : Arr F n m) (r : Row n (m+2))
    {a b c : Fin n} (h : feat A c = feat A a + feat A b) : block A r a b = 0 := by
  have w := block_add A r h c
  rw [block_diag,block_comm A r c a,block_comm A r c b,block_add A r h,
    block_add A r h,block_diag,block_diag,block_comm A r b a,
    zero_add,_root_.add_zero,← two_mul] at w
  exact (mul_eq_zero.mp w.symm).resolve_left odd

theorem no_quad (odd : (2:F) ≠ 0) (A : Arr F n m) (r : Row n (m+2))
    {i j a u v w : Fin n} (nz : block A r i j ≠ 0)
    (h : feat A u = feat A a + feat A i) (k : feat A v = feat A a + feat A j)
    (g : feat A w = feat A u + feat A j) : False := by
  have t := null_sum odd A r g
  rw [block_comm,block_add A r h,block_comm A r j a,null_sum odd A r k,zero_add,
    block_comm] at t
  exact nz t

theorem isolated (A : Arr F n m) (G : Finset (Fin n)) (d : m+1 < n) (h : ¬Bad A)
    (none : ∀ i ∈ G, ∀ j ∈ G, ∀ r, block A r i j = 0) :
    ∃ (j : Fin n) (s : Row n (m+1)), feat A j s ≠ 0 ∧ ∀ i ∈ G, feat A i s = 0 := by
  by_cases u : ∃ i ∈ G, ∃ r, feat A i r ≠ 0
  · obtain ⟨i,hi,r,hr⟩ := u
    have hit : ∃ l, i = r l := by
      by_contra t
      exact hr (basis_miss A fun l hl => t ⟨l,hl⟩)
    obtain ⟨l,rfl⟩ := hit
    obtain ⟨j,hj⟩ := outside d r
    have miss (a) : j ≠ cut l r a := hj _
    let s : Row n (m+1) := ⟨add j (cut l r),add_inj (cut_inj r.injective l) miss⟩
    refine ⟨j,s,?_,?_⟩
    · change minor (add (basisAt (r l)) A) r ≠ 0 at hr
      rw [basis_hit A r.injective] at hr
      exact (basis_head A miss).trans_ne hr
    have away (a) : r l ≠ s a := by
      cases a using Fin.cases with
      | zero => exact (hj _).symm
      | succ a =>
        simp only [s,Embedding.coeFn_mk,add_succ]
        exact r.injective.ne (skipAt_ne l a).symm
    let t : Row n (m+2) := ⟨add (r l) s,add_inj s.injective away⟩
    exact fun a ha => (basis_head (add (basisAt a) A) away).symm.trans (none _ hi a ha t)
  push Not at u
  obtain ⟨j,s,t⟩ := active h (by omega)
  exact ⟨j,s,t,fun i hi => u i hi s⟩
