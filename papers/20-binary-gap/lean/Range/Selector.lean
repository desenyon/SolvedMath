module
public import Range.Path
@[expose] public section
noncomputable section
namespace BinaryRange
open Finset
variable {R J : Type*} [CommRing R] [DecidableEq J]

def Subsum (x : J → R) (s : Finset J) (v : R) := ∃ t ⊆ s, v = ∑ j ∈ t, x j

omit [DecidableEq J] in
theorem annihilate {x : J → R} (hx : ∀ i, x i * x i=0) {s : Finset J}
    {v : R} (hv : Subsum x s v) : (∏ i ∈ s, x i)*v = 0 := by
  obtain ⟨t,ht,rfl⟩ := hv
  rw [mul_sum]
  exact sum_eq_zero fun _ hi => vanish hx (ht hi)

theorem selector {x : J → R} (hx : ∀ i, x i*x i=0)
    (s : Finset J) (hs : s.Nonempty) :
    ∃ B, Makes (Subsum x s) (#s-1) B ∧
      B*(∑ i ∈ s, x i) = (2^(#s-1):R)*(∏ i ∈ s, x i) ∧
      ∀ d : ℤ, 0 ≤ d → d ≤ 2^(#s-1) → ∃ v, Subsum x s v ∧ B*v=(d:R)*(∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨B,hB,e,g⟩ := ih hn
      have hp := card_pos.mpr hn
      let z := ∑ j ∈ s, x j
      let Y := ∏ j ∈ s, x j
      let u := x i+z
      have eu : u=∑ j ∈ insert i s, x j := (sum_insert hi).symm
      have hu : Subsum x (insert i s) u := ⟨_,Subset.rfl,eu⟩
      have hsub {v : R} (h : Subsum x s v) : Subsum x (insert i s) v := by
        obtain ⟨t,ht,he⟩ := h
        exact ⟨t,ht.trans (subset_insert ..),he⟩
      have hz : Subsum x s z := ⟨_,Subset.rfl,rfl⟩
      have ev (v : R) (hv : Subsum x s v) :
          B*u*v=B*v*x i := by
        rw [show u=x i+z from rfl,mul_add,add_mul,show B*z=_ from e,mul_assoc _ Y v,
          annihilate hx hv,mul_zero,add_zero,mul_right_comm]
      have ei : B*u*x i = (2^(#s-1):R)*(x i*Y) := by
        rw [show u=x i+z from rfl,mul_add,add_mul,mul_assoc B,hx,mul_zero,zero_add,show B*z=_ from e]
        dsimp [Y]; ring
      rw [card_insert_of_notMem hi,Nat.add_sub_cancel,prod_insert hi,← eu]
      refine ⟨B*u,?_,?_,?_⟩
      · have h := (hB.weaken fun _ h => hsub h).mul (Makes.one hu)
        rwa [Nat.sub_add_cancel hp] at h
      · calc
          B*u*u = B*u*x i+B*u*z := mul_add _ _ _
          _ = _ := by
            rw [ev z hz,ei,show B*z=_ from e,show (2:R)^#s=2^(#s-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hp]]
            dsimp [Y]; ring
      · intro d hd hupp
        rw [show (2:ℤ)^#s=2^(#s-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hp]] at hupp
        by_cases h : d≤2^(#s-1)
        · obtain ⟨v,hv,he⟩ := g d hd h
          exact ⟨v,hsub hv,by rw [ev v hv,he];ring⟩
        · obtain ⟨v,hv,he⟩ := g (d-2^(#s-1)) (by omega) (by omega)
          refine ⟨x i+v,?_,?_⟩
          · obtain ⟨t,ht,rfl⟩ := hv
            exact ⟨insert i t, insert_subset_insert i ht,
              (sum_insert (fun h => hi (ht h))).symm⟩
          · rw [mul_add,ei,ev v hv,he]
            dsimp [Y]; push_cast; ring
    · rw [not_nonempty_iff_eq_empty.mp hn]
      refine ⟨1,by simpa using Makes.empty (Subsum x ({i} : Finset J)),by simp,?_⟩
      intro d hd he
      simp at he
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
      · exact ⟨0,⟨∅,empty_subset _,by simp⟩,by simp⟩
      · exact ⟨x i,⟨{i},Subset.rfl,by simp⟩,by simp⟩

end BinaryRange
