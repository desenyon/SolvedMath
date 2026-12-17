import Eliminate

/-! A simultaneous integer dual for any finite set of attainable tests
on a residual set. No assumptions on the indegrees are needed. -/
open Finset
namespace Triangle
noncomputable section
open ArcDual
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}

theorem Residual.finite_dual (h : Residual r T) (F : Finset (V → ℤ))
    (ha : ∀ f ∈ F, Attains r f) :
    ∃ q : V → ℤ, (∀ v ∈ T, 0 < q v) ∧ ∀ f ∈ F, dot T q f ≤ 0 := by
  classical
  suffices goal : ∀ S ⊆ T, (∀ f ∈ F, ∀ v ∈ T, v ∉ S → 0 ≤ f v) →
      ∃ q : V → ℤ, (∀ v ∈ T, 0 < q v) ∧ ∀ f ∈ F, dot T q f ≤ 0 by
    exact goal T (Subset.refl _) fun _ _ _ k l => (l k).elim
  intro S
  induction S using Finset.induction_on generalizing F with
  | empty =>
    intro _ nn
    refine ⟨fun _ => 1,fun _ _ => Int.zero_lt_one,?_⟩
    intro f hf
    exact le_of_eq (sum_eq_zero fun v hv => by
      rw [h.equal _ (ha f hf) (fun u hu => nn f hf u hu (notMem_empty u)) v hv,mul_zero])
  | @insert x S hx ih =>
    intro hs nn
    let K := F.filter fun f => 0 ≤ f x
    let L := F.filter fun f => 0 < f x
    let R := F.filter fun g => g x < 0
    let G := K ∪ (L ×ˢ R).image (fun a => cancelAt x a.1 a.2)
    have ok (u) (hu : u ∈ G) : Attains r u ∧ ∀ v ∈ T, v ∉ S → 0 ≤ u v := by
      rcases mem_union.mp hu with hu|hu
      · obtain ⟨hf,hp⟩ := mem_filter.mp hu
        refine ⟨ha u hf,?_⟩
        intro v hv hn
        by_cases e : v = x
        · exact e.symm ▸ hp
        exact nn u hf v hv (fun k => (mem_insert.mp k).elim e hn)
      obtain ⟨⟨f,g⟩,hfg,rfl⟩ := mem_image.mp hu
      obtain ⟨hl,hr⟩ := mem_product.mp hfg
      obtain ⟨hf,hp⟩ := mem_filter.mp hl
      obtain ⟨hg,hm⟩ := mem_filter.mp hr
      change 0 < f x at hp
      change g x < 0 at hm
      change f ∈ F at hf
      change g ∈ F at hg
      have hk := neg_pos.mpr hm
      refine ⟨?_,?_⟩
      · have a := ((ha g hg).scale (f x).toNat).add ((ha f hf).scale (-g x).toNat)
        rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hk.le] at a
        exact a
      intro v hv hn
      change 0 ≤ f x * g v + (-g x) * f v
      by_cases e : v = x
      · rw [e,neg_mul,mul_comm (g x),add_neg_cancel]
      have k : v ∉ insert x S := fun a => (mem_insert.mp a).elim e hn
      exact add_nonneg (mul_nonneg hp.le (nn g hg v hv k)) (mul_nonneg hk.le (nn f hf v hv k))
    obtain ⟨q,hq,hg⟩ := ih G (fun u hu => (ok u hu).1) ((subset_insert x S).trans hs)
      (fun u hu => (ok u hu).2)
    refine restore x (hs (mem_insert_self x S)) F q hq ?_ ?_
    · exact fun f hf hp => hg f (mem_union_left _ (mem_filter.mpr ⟨hf,hp⟩))
    intro f hf hp g hgm hm
    exact hg _ (mem_union_right _ (mem_image.mpr ⟨(f,g),mem_product.mpr
      ⟨mem_filter.mpr ⟨hf,hp⟩,mem_filter.mpr ⟨hgm,hm⟩⟩,rfl⟩))

end
end Triangle
