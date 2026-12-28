module
public import E.Matching
public import E.Push

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

variable {V R : Type} [DecidableEq V] [CommRing R] (i j : V) (A : Weights V R)

def trans (i j : V) := (swap i j).finsetCongr

theorem trans_insert {T : Finset V} (hi : i ∉ T) (hj : j ∉ T) :
    trans i j (insert j T) = insert i T := by
  have u : T.map (swap i j).toEmbedding = T := by
    ext l
    rw [mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa only [Equiv.toEmbedding_apply,swap_apply_of_ne_of_ne (show a ≠ i from fun t =>
        hi (t ▸ ha)) (show a ≠ j from fun t => hj (t ▸ ha))]
    intro h
    exact ⟨l,h,swap_apply_of_ne_of_ne (fun t => hi (t ▸ h)) (fun t => hj (t ▸ h))⟩
  simp only [trans,finsetCongr_apply,map_insert,u,Equiv.toEmbedding_apply,swap_apply_right]

theorem trans_mem (E : Finset V) : i ∈ trans i j E ↔ j ∈ E := by
  simp only [trans,finsetCongr_apply,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a,ha,e⟩
    rw [(swap i j).injective (e.trans (swap_apply_right i j).symm)] at ha
    exact ha
  exact fun h => ⟨j,h,swap_apply_right i j⟩

def merge (E : Finset V) := if j ∈ E then A E - A (trans i j E) else A E

variable [Fintype V] {U : Finset V} {r : ℕ}

theorem merge_skip (hj : j ∉ U) : pm r (merge i j A) U = pm r A U :=
  pm_congr fun _ h => ite_eq_right (fun a => hj (h a))

theorem merge_at (hi : i ∉ U) (hj : j ∉ U) :
    pm (r+1) (merge i j A) (insert j U) =
      pm (r+1) A (insert j U) - pm (r+1) A (insert i U) := by
  rw [star _ hj,star _ hj,star _ hi,← sum_sub_distrib]
  apply sum_congr rfl
  intro E he
  have h := (mem_powersetCard.mp he).1
  rw [merge_skip i j A (fun v => hj (mem_sdiff.mp v).1)]
  simp only [merge,mem_insert_self,↓reduceIte,trans_insert i j (mt (@h i) hi) (mt (@h j) hj),sub_mul]

variable [Fintype R] (p : Weights V (Dist R))

def mixed (E : Finset V) := if j ∈ E then diff (p E) (p (trans i j E)) else p E

omit [Fintype V] in
theorem mixed_ok {M : Mix} (hp : ∀ E, Allowed M (p E)) (E : Finset V) :
    Allowed M (mixed i j p E) := by
  unfold mixed
  split
  · exact diff_allowed M (hp _) _
  exact hp _

theorem merge_avg (g : Weights V R → ℝ)
    (hg : ∀ A B : Weights V R, (∀ E, i ∉ E → A E = B E) → g A = g B) :
    avg (joint p) (fun A => g (merge i j A)) = avg (joint (mixed i j p)) g := by
  let q := fun E => p (trans i j E)
  let f := fun (E : Finset V) (a b : R) => if j ∈ E then a-b else a
  have u (E : Finset V) (y : R) :
      avg (q E) (fun b => mass (p E) (fun a => f E a b) y) = (mixed i j p E).wt y := by
    by_cases t : j ∈ E
    · simp only [f,t,↓reduceIte,mass_sub,mixed,diff,q]
    simp only [f,t,↓reduceIte,mass_id,avg_const,mixed]
  rw [block_sample p (fun E => i ∈ E),← push_joint_two p q _ f u g,avg_comm (joint q)]
  apply avg_eq
  intro a
  rw [sample_perm p (trans i j)]
  apply avg_eq
  intro b
  apply hg
  intro E h
  by_cases t : j ∈ E <;>
    simp [merge,f,h,t,trans_mem]
