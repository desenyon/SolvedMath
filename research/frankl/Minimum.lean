import Universal
/-! Choose an obstruction of least active ground size. Minimality is
among weighted families. The original ground type is allowed to be infinite. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ}

structure Failure (r : X → Finset V) (w : X → ℝ) : Prop where
  table : Table r
  mass : Mass r w
  rare : ∀ y ∈ ground r, score r w y < 0

def Defeat (V : Type) [DecidableEq V] (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (r : X → Finset V) (w : X → ℝ),
    (ground r).card = n ∧ Failure r w

structure Least (r : X → Finset V) (w : X → ℝ) : Prop extends Failure r w where
  least : ∀ m, Defeat V m → (ground r).card ≤ m

theorem choose_least (hn : ¬Conjecture) :
    ∃ (V X : Type) (_ : DecidableEq V) (_ : Fintype X) (r : X → Finset V)
      (w : X → ℝ), Least r w := by
  classical
  have h := mt real_iff.mpr hn
  unfold RealVersion at h
  push Not at h
  obtain ⟨V,X,dec,fi,r,w,t,m,d⟩ := h
  have ex : ∃ n, Defeat V n := ⟨_,X,fi,r,w,rfl,t,m,d⟩
  obtain ⟨Y,fy,s,v,e,b⟩ := Nat.find_spec ex
  exact ⟨V,Y,dec,fy,s,v,b,fun n h => e.trans_le (Nat.find_min' ex h)⟩

structure Common (r : X → Finset V) (p : V → ℝ) : Prop extends Law r p where
  safe : ∀ w, Mass r w → 0 ≤ ∑ y ∈ ground r, p y * score r w y

theorem Least.smaller (b : Least r w) {Y : Type} [Fintype Y] {s : Y → Finset V}
    (t : Table s) (small : (ground s).card < (ground r).card) :
    ∃ p, Common s p := by
  have win (u) (hu : Mass s u) : ∃ y ∈ ground s, 0 ≤ score s u y := by
    by_contra! h
    exact small.not_ge (b.least _ ⟨Y,inferInstance,s,u,rfl,t,hu,h⟩)
  have ne : ∃ u, Mass s u := ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  obtain ⟨p,hp,d,g⟩ := (mass_tests s).distribution (ground s) ne win
  exact ⟨p,⟨hp,d⟩,g⟩

theorem Failure.no_single (b : Failure r w) {x : V} (hx : x ∈ ground r) :
    ¬∃ a, r a = {x} := by
  classical
  rintro ⟨a,ha⟩
  let H := univ.filter (fun i => x ∈ r i)
  let N := univ.filter (fun i => x ∉ r i)
  let f i := (b.table.join a i).choose
  have e (i) : r (f i) = insert x (r i) := by
    rw [show r (f i) = _ from (b.table.join a i).choose_spec,ha,singleton_union]
  have inj : Set.InjOn f N := by
    intro i hi j hj eq
    have h := congrArg (fun l => (r l).erase x) eq
    apply b.table.inj
    simpa only [e,erase_insert (mem_filter.mp hi).2,erase_insert (mem_filter.mp hj).2] using h
  have sub : N.image f ⊆ H := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [H,e]
  have le : (∑ i ∈ N, w i) ≤ ∑ i ∈ H, w i := by
    calc
      _ ≤ ∑ i ∈ N, w (f i) := sum_le_sum fun i _ => b.mass.inc (by rw [e]; exact subset_insert _ _)
      _ = ∑ j ∈ N.image f, w j := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => b.mass.pos i
  apply (b.rare x hx).not_ge
  simpa [score,sign,mul_ite,sum_ite,H,N] using sub_nonneg.mpr le
end
end Frankl
