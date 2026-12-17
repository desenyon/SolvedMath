import Tiers.Frame
import Tiers.Residual

/-! When all indegrees are at least d−1, any hypothetical
counterexample has an exact-degree support with a transitive triple. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

def HasShortcut (r : V → V → Prop) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, r a b ∧ r b c ∧ r a c

structure TightCore (r : V → V → Prop) (d : ℕ) (S : Finset V) (q : V → ℤ) : Prop where
  charges : Charges r S q
  cover : ∀ v, ∃ u ∈ S, r u v
  degrees : ∀ u ∈ S, (firstNeighbors r u).card = d ∧ (incoming r u).card + 1 = d
  triple : HasShortcut r S

open scoped Classical in
def critical (r : V → V → Prop) (d : ℕ) := univ.filter fun u =>
  (firstNeighbors r u).card = d ∧ (incoming r u).card + 1 = d

@[simp] theorem mem_critical {u : V} : u ∈ critical r d ↔
    (firstNeighbors r u).card = d ∧ (incoming r u).card + 1 = d := by
  classical
  simp [critical]

theorem residual_core [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 1) :
    Fintype.card V = 3*d ∧ ∃ T, Residual r T ∧ T ⊆ critical r d ∧
      ∃ S ⊆ T, ∃ q, TightCore r d S q := by
  classical
  have he := (boundary hr ht hn ho hi).1
  have hm (u : V) : 0 ≤ margin r u := by
    have := hi u
    have := margin_bounds hr hn (ho u)
    omega
  obtain ⟨T,hT⟩ := residual hr
  have hz := hT.tight hr ht hm
  obtain ⟨S,hs,q,hq⟩ := charged_rows (hT.balanced hr ht hm)
  have hir : Irreducible r := fun _ hne hc =>
    no_omission hr hn hi (closed_size hr ht ho hne hc) hc
  have hd := d_ge_two hr ht hn ho
  have hp := hq.balanced.cover hr ht hir (fun u => by have := ho u;omega)
  have hrow (u : V) (hu : u ∈ T) : Row r d u ∧ (incoming r u).card + 1 = d := by
    have := partition hr u
    have := hi u
    have := ho u
    have hk := hz u hu
    unfold margin at hk
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  have hsub : T ⊆ critical r d := fun u hu =>
    mem_critical.mpr ⟨(hrow u hu).1.1,(hrow u hu).2⟩
  refine ⟨he,T,hT,hsub,S,hs,q,hq,hp,fun u hu => mem_critical.mp (hsub (hs hu)),?_⟩
  by_contra hntr
  have hsparse : ShortcutFree r S := fun i hi j hj k hk e f g =>
    hntr ⟨i,hi,j,hj,k,hk,e,f,g⟩
  have hno : NoShortcuts r S q := ⟨hr,ht,hsparse,hq,hp⟩
  obtain ⟨a,b,c,e,hc,hs'⟩ := hno.cycle
  exact cycle_contradiction hr ht he ho hc hs' hq hp (fun u hu => (hrow u (hs hu)).1)

end
end Triangle
