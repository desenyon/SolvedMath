module
public import N.Covers

@[expose] public section
noncomputable section
namespace Gap
open Module Set Submodule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {p d h k : ℕ} {B : Set (Vec K d)} {o : Vec K d → ℕ}
theorem no_earlier (h : FreeBase (plane K d) o B) {x y : Vec K d}
    (hy : y ∈ (plane K d).E) (e : o y < o x) :
    pt y ∉ span K (pt '' {b ∈ B | o x ≤ o b}) := by
  intro a
  let S := {b ∈ B | o x ≤ o b}
  have s : S ⊆ B := fun _ w => w.1
  have b : y ∉ S := fun u => e.not_ge u.2
  have D : (plane K d).Dep (insert y S) := by
    refine Matroid.dep_iff.mpr ⟨?_,insert_subset hy (s.trans h.1.subset_ground)⟩
    intro p
    exact ((linearIndepOn_insert b).mp (linear_iff.mp p)).2 a
  obtain ⟨C,hC,g⟩ := D.exists_isCircuit_subset
  have z : y ∈ C := by
    by_contra k
    apply g.not_indep
    apply h.1.indep.subset
    intro i hi
    rcases hC hi with rfl|u
    · exact (k hi).elim
    exact s u
  apply h.2 C g y z
  · intro i hi
    rcases hC hi with rfl|u
    · exact le_rfl
    exact e.le.trans u.2
  rintro i ⟨hi,r⟩
  exact s ((mem_insert_iff.mp (hC hi)).resolve_left r)

theorem pair_early (g : FreeBase (plane K d) o B) (u : Function.Injective o)
    {x y} (f : x ∈ B) (w : y ∈ B) (e : o x < o y) : x ∈ early o := by
  refine ⟨y-x,fun t ht => ?_⟩
  let z := x + t • (y-x)
  have a : z ≠ x := by
    intro h
    have b : t • (y-x) = 0 := add_eq_left.mp h
    exact (sub_ne_zero.mpr (show y ≠ x from fun r => e.ne (congrArg o r.symm)))
      ((smul_eq_zero.mp b).resolve_left ht)
  apply lt_of_le_of_ne _ (fun r => a (u r.symm))
  by_contra! l
  apply no_earlier g (show z ∈ (plane K d).E from mem_univ _) l
  have j (b) (m : b ∈ B) (s : o x ≤ o b) :
      pt b ∈ span K (pt '' {b ∈ B | o x ≤ o b}) := subset_span ⟨b,⟨m,s⟩,rfl⟩
  have p := j x f le_rfl
  have q := add_mem p (smul_mem _ t (sub_mem (j y w e.le) p))
  simpa [pt,z,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk] using q

variable {V : Type}

theorem plain_count [Finite V] (S : Set V) {A : Fin k → Set V} (h : Covers S A)
    {a : ℕ} (g : ∀ i, (A i).ncard ≤ a) : S.ncard ≤ k*a := by
  induction k generalizing S with
  | zero =>
    have q : S ⊆ (∅ : Set V) := by
      intro x hx
      obtain ⟨i,_⟩ := h x hx
      exact Fin.elim0 i
    simpa using Set.ncard_le_ncard q
  | succ k ih =>
    have f : Covers (S \ A 0) (fun i : Fin k => A i.succ) := by
      rintro x ⟨hx,hy⟩
      obtain ⟨i,u⟩ := h x hx
      cases i using Fin.cases with
      | zero => exact (hy u).elim
      | succ j => exact ⟨j,u⟩
    have b : S ⊆ (S \ A 0) ∪ A 0 := by
      intro x hx
      by_cases e : x ∈ A 0
      · exact Or.inr e
      exact Or.inl ⟨hx,e⟩
    rw [Nat.succ_mul]
    exact (Set.ncard_le_ncard b).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (ih _ f fun i => g i.succ) (g 0)))

theorem cover_count [Finite V] (S H : Set V) {A : Fin k → Set V} (h : Covers S A)
    {a : ℕ} (g : ∀ i, (A i \ H).ncard ≤ a) : S.ncard ≤ H.ncard + k*a := by
  have f : Covers (S \ H) (fun i => A i \ H) := by
    rintro x ⟨hx,hy⟩
    obtain ⟨i,u⟩ := h x hx
    exact ⟨i,u,hy⟩
  have b : S ⊆ H ∪ (S \ H) := fun x hx => or_iff_not_imp_left.mpr fun n => ⟨hx,n⟩
  exact (Set.ncard_le_ncard b).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (plain_count _ f g) _))

theorem obstruction (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (v : 0 < p) (l : d+1 ≤ p)
    (w : OrderedCover (plane K d) k) : (p^d)^h ≤ (p^d-1)^h + k := by
  obtain ⟨o,u,A,g,c⟩ := w
  have y : Function.Injective o := fun _ _ a => u (mem_univ _) (mem_univ _) a
  have t (i) : (A i \ early o).ncard ≤ 1 := by
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro x hx z hz
    rcases lt_trichotomy (o x) (o z) with a|a|a
    · exact (hx.2 (pair_early (g i) y hx.1 hz.1 a)).elim
    · exact y a
    exact (hz.2 (pair_early (g i) y hz.1 hx.1 a)).elim
  have a := cover_count _ _ c t
  rw [population,q,← pow_mul,mul_comm h d,pow_mul,mul_one] at a
  exact a.trans (Nat.add_le_add_right (first_bound r q v l o) k)
