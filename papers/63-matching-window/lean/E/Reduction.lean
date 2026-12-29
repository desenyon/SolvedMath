module
public import E.Scale

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m : ℕ} {D : Data} {w : Fin n → ℝ}
  {L : Laws F n (m+1)} {A : ℝ}

theorem improve (r : Ready D) (s : safe D) (z : Interior D w) (h : Admits D w L)
    (f : Arr F n (m+1) → ℝ) :
    ∃ (L' : Laws F n (m+1)) (d : Fin n → F), (∀ i, d i ≠ 0) ∧
      Admits D w (rest L') ∧ (∀ i, DecayLaw D.l (w i) (L' 0 i)) ∧
      avg (entries L) f ≤ avg (entries L') (fun X => f (scaled d X)) := by
  let t := fun i => D.edge (w i)
  have a (i) : 0 ≤ t i := edge_nn r (by linarith [z.lower i] : 0 ≤ w i)
  have b (i) : t i ≤ 1 := (edge_le _ _).trans (by norm_num)
  let g := fun y => avg (entries (rest L)) (fun X => f (add y X))
  obtain ⟨x,y,u,p⟩ := column_extreme t a b (L 0) (h 0) g
  let d := fun i => y i - x i
  have ne (i) : d i ≠ 0 := sub_ne_zero.mpr (u i)
  let q := fun i => twoLaw (t i) (a i) (b i) (x i) (y i)
  let M := add q (rest L)
  refine ⟨tilted d ne M,d,ne,?_,?_,?_⟩
  · intro j i v
    simp only [rest,tilted,M,add_succ,tilt]
    exact h j.succ i _
  · intro i
    exact tilt_decay (a i) (b i) (x i) (y i) (ne i)
      (edge_power r s (z.lower i) (z.max r i))
  rw [← scale_avg,split_entries,avg_comm,split_entries,avg_comm (entries (rest M))]
  have eq : rest M = rest L := by funext i; simp [rest,M]
  rw [eq]
  exact p

theorem reduction (r : Ready D) (s : safe D) (z : Interior D w) (h : Admits D w L)
    (step : ∀ L' : Laws F n (m+1), Admits D w (rest L') →
      (∀ i, DecayLaw D.l (w i) (L' 0 i)) → Bound L' A) :
    Bound L A := by
  constructor
  · intro e
    obtain ⟨M,d,u,b,a,p⟩ := improve r s z h (fun X => ind (Bad X))
    simp only [bad_scaled d u] at p
    exact p.trans ((step M b a).1 e)
  intro e y
  subst n
  have sq : ∀ (d : Fin (m+1) → F), (∀ i, d i ≠ 0) →
      ∃ v : F, ∀ X : Arr F (m+1) (m+1), pm (scaled d X) = y ↔ pm X = v := by
    intro d u
    have t : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => u _)
    refine ⟨y/(∏ i, d i),fun X => ?_⟩
    rw [pm_scaled,eq_div_iff t,mul_comm]
  apply abs_le.mpr
  constructor
  · obtain ⟨M,d,u,b,a,p⟩ := improve r s z h (fun X => (-1)*ind (pm X=y))
    obtain ⟨v,f⟩ := sq d u
    simp only [f,avg_mul] at p
    have t := (abs_le.mp ((step M b a).2 rfl v)).1
    change -(A) ≤ pr (entries L) (fun X => pm X = y) - 1/size F
    unfold pr at t ⊢
    linarith only [t,p]
  obtain ⟨M,d,u,b,a,p⟩ := improve r s z h (fun X => ind (pm X=y))
  obtain ⟨v,f⟩ := sq d u
  simp only [f] at p
  exact (sub_le_sub p le_rfl).trans (abs_le.mp ((step M b a).2 rfl v)).2
