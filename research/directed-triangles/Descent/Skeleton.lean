import Descent.Module

/-! Consequences for the smallest nontrivial quotient of the residual
rows when no smaller graph attains the one-third threshold. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S T U D : Finset V}
  {g f : V → V} {d : ℕ} {x y z w : V}


structure Skeleton (r : V → V → Prop) (S : Finset V) : Prop extends SquarePaths r S where
  prime : PrimeSet r S
  cover : ∀ x ∈ S, ∃ y ∈ S, r y x
  weights : ∃ q : V → ℤ, (∀ x ∈ S, 0 < q x) ∧ ∀ x ∈ S, 0 ≤ ∑ u ∈ S, q u * entry r u x
  out_fork : ¬OutTournaments r S
  in_fork : ¬∀ x ∈ S, CompleteOn r (leftRows r S x)

theorem ActiveCore.skeleton (k : ActiveCore r d T) (h2 : 2 ≤ T.card) (h : ¬Smaller r) :
    ∃ S ⊆ T, Skeleton r S ∧ ∃ g, Collapse r T S g := by
  obtain ⟨S,hs,hp,g,hg⟩ := prime_collapse r h2
  have m := hg.project k
  refine ⟨S,hg.sub,⟨m.paths k.ht,hp,fun _ hx => m.cover k.ht hs hx,?_,
    fun hw => h (m.smaller k.ht hs (.inl hw)),fun hw => h (m.smaller k.ht hs (.inr hw))⟩,
    g,hg⟩
  obtain ⟨q,hq⟩ := k.balanced.positive
  refine ⟨fun i => ∑ x ∈ part g T i, q x,?_,fun _ hi => m.nonnegative hq hi⟩
  intro i hi
  exact sum_pos (fun x hx => hq.pos x (mem_part.mp hx).1) (m.onto i hi)

namespace Skeleton
variable (k : Skeleton r S)
include k

theorem link (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    r x y ∨ r y x ∨ ∃ u ∈ S, r x u ∧ r u y := by
  by_cases e : r x y
  · exact .inl e
  by_cases f : r y x
  · exact .inr (.inl f)
  exact .inr (.inr (k.via x hx y hy (mem_neutral.mpr ⟨hne.symm,e,f⟩)))

theorem escape (hx : x ∈ S) (hy : y ∈ S) (e : r x y) :
    ∃ u ∈ S, r y u ∧ ¬r x u := by
  obtain ⟨u,hu,v,_,ey,euv,evx⟩ := k.sq x hx y hy e
  exact ⟨u,hu,ey,fun ex => k.ht ⟨x,u,v,ex,euv,evx⟩⟩

theorem opposite {u v : V} (e₁ : r x u) (e₂ : r u y) (e₃ : r y v) (e₄ : r v x) :
    entry r x y = -1 :=
  entry_minus.mpr (Cycle.diagonal (show Cycle r x u y v from ⟨e₁,e₂,e₃,e₄⟩) k.hr k.ht)

theorem shortcut : HasShortcut r S := by
  classical
  obtain ⟨q,hp,hq⟩ := k.weights
  have comp (x) (hx : x ∈ S) : ∑ u ∈ absent r S x, q u ≤ ∑ u ∈ leftRows r S x, q u := by
    have e := hq x hx
    simp only [entry,mark,blank,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      ← sum_filter,sub_nonneg] at e
    exact e
  by_contra hn
  have sub (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : r x y) :
      leftRows r S x ⊆ absent r S y := by
    intro u hu
    obtain ⟨hu,f⟩ := mem_left.mp hu
    exact mem_absent.mpr ⟨hu,(two_steps k.hr k.ht f e).resolve_left
      (fun l => hn ⟨u,hu,x,hx,y,hy,f,e,l⟩)⟩
  have mono (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : r x y) :
      ∑ u ∈ leftRows r S x, q u ≤ ∑ u ∈ leftRows r S y, q u :=
    (sum_le_sum_of_subset_of_nonneg (sub x hx y hy e)
      (fun u hu _ => (hp u (mem_absent.mp hu).1).le)).trans (comp y hy)
  apply k.in_fork
  intro y hy x hx z hz hne
  obtain ⟨hx,exy⟩ := mem_left.mp hx
  obtain ⟨hz,ezy⟩ := mem_left.mp hz
  by_contra hno
  obtain ⟨u,hu,exu,euz⟩ := k.via x hx z hz (mem_neutral.mpr ⟨hne.symm,not_or.mp hno⟩)
  have hm : u ∈ absent r S y := sub z hz y hy ezy (mem_left.mpr ⟨hu,euz⟩)
  have hnot : u ∉ leftRows r S x := fun h => k.hr.asymmetric exu (mem_left.mp h).2
  have hlt : ∑ t ∈ leftRows r S x, q t < ∑ t ∈ absent r S y, q t := by
    have he := sum_le_sum_of_subset_of_nonneg (insert_subset hm (sub x hx y hy exy))
      (f := q) (fun v hv _ => (hp v (mem_absent.mp hv).1).le)
    rw [sum_insert hnot] at he
    have := hp u hu
    omega
  obtain ⟨a,ha,b,hb,e,f,g⟩ := k.sq x hx y hy exy
  exact (not_le.mpr (hlt.trans_le (comp y hy))) ((mono y hy a ha e).trans
    ((mono a ha b hb f).trans (mono b hb x hx g)))

end Skeleton

end
end Triangle
