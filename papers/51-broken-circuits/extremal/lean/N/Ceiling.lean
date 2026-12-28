module
public import N.Covers

@[expose] public section
noncomputable section
namespace Gap
open Set
open scoped Classical

variable {V : Type} {M : Matroid V} {d : ℕ}

def bcdec (M : Matroid V) := sInf {k | OrderedCover M k}
def rbcdec (M : Matroid V) (B : Set V) := sInf {k | RootedCover M B k}
def dec (M : Matroid V) := sInf {k | Layers M M.E k}
def density (M : Matroid V) := sInf {k | Density M k}

variable [Fintype V]

omit [Fintype V] in
theorem basis_size {B : Set V} (g : M.IsBase B) :
    B.ncard = M.eRank.toNat := by rw [← g.encard_eq_eRank];rfl

theorem fixed_order (s : PairwiseIndependent M) (r : M.eRank.toNat = d+1)
    {o : V → ℕ} (u : InjOn o M.E) :
    ∃ k, k+d = M.E.ncard ∧ ∃ A : Fin k → Set V, (∀ i, FreeBase M o (A i)) ∧ Covers M.E A := by
  obtain ⟨B,g⟩ := M.exists_isBase
  have t : 0 < B.ncard := by rw [basis_size g,r];omega
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp t
  obtain ⟨T,w,_⟩ := containing s u (g.subset_ground hx)
  let S := M.E \ T
  let j := Fintype.equivFin S
  choose A h f using fun y : S => containing s u y.property.1
  refine ⟨Fintype.card S + 1,?_,Fin.cons T (fun i => A (j.symm i)),?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    have p := Set.ncard_sdiff_add_ncard_of_subset w.1.subset_ground
    rw [basis_size w.1,r] at p
    unfold S
    omega
  · intro i
    cases i using Fin.cases with
    | zero => exact w
    | succ i => simpa using h (j.symm i)
  intro y hy
  by_cases a : y ∈ T
  · exact ⟨0,a⟩
  let z : S := ⟨y,hy,a⟩
  exact ⟨(j z).succ,by simpa using f z⟩

theorem chosen (s : PairwiseIndependent M) (r : M.eRank.toNat = d+1) (B : Set V) :
    ∃ k, k+d = M.E.ncard ∧ RootedCover M B k := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin V
  let o : V → ℕ := fun x => if x ∈ B then (e x).val else n+(e x).val
  have u : Set.InjOn o M.E := by
    intro x _ y _ h
    apply e.injective
    apply Fin.ext
    unfold o at h
    split at h <;> split at h <;> omega
  obtain ⟨k,w,p⟩ := fixed_order s r u
  refine ⟨k,w,o,u,?_,p⟩
  rintro x hx y ⟨_,hy⟩
  simp only [o,ite_eq_left hx,ite_eq_right hy]
  omega

theorem attained (s : PairwiseIndependent M) (r : M.eRank.toNat = d+1) :
    OrderedCover M (bcdec M) := by
  obtain ⟨k,_,w⟩ := chosen s r ∅
  exact Nat.sInf_mem (s:={i | OrderedCover M i}) ⟨k,forget w⟩

theorem ceiling (s : PairwiseIndependent M) (r : M.eRank.toNat = d+1)
    (l : 1 ≤ d) (B : Set V) :
    bcdec M ≤ rbcdec M B ∧ rbcdec M B + d ≤ M.E.ncard ∧
    M.E.ncard ≤ 1 + d*density M ∧ rbcdec M B ≤ d*density M := by
  obtain ⟨k,w,p⟩ := chosen s r B
  have a : RootedCover M B (rbcdec M B) :=
    Nat.sInf_mem (s:={i | RootedCover M B i}) ⟨k,p⟩
  have b : rbcdec M B ≤ k := Nat.sInf_le (s:={i | RootedCover M B i}) p
  have y : Density M M.E.ncard := by
    intro S h t
    exact (ncard_le_ncard h).trans (by
      have := Nat.mul_le_mul_left M.E.ncard (show 1 ≤ (M.eRk S).toNat-1 by omega)
      rw [mul_one] at this
      omega)
  have z : Density M (density M) := Nat.sInf_mem (s:={i | Density M i}) ⟨_,y⟩
  have m := z M.E Subset.rfl (by rw [Matroid.eRk_ground,r];omega)
  rw [Matroid.eRk_ground,r,Nat.add_sub_cancel,mul_comm] at m
  exact ⟨Nat.sInf_le (s:={i | OrderedCover M i}) (forget a),by omega,m,by omega⟩
