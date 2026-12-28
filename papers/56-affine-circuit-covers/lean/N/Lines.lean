module
public import N.Family

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical
variable {K : Type} [Field K] {d : ℕ}
theorem hits {x y : K} (h : x ≠ y) {a b c r : K}
    (u : a*x+b = c*x+r) (v : a*y+b = c*y+r) : a = c ∧ b = r := by
  have z : (a-c)*(x-y) = 0 := by
    linear_combination u - v
  have g := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr h))
  subst c
  exact ⟨rfl,add_left_cancel u⟩

theorem unique {i j : Index d K} {p q}
    (ne : p ≠ q) (ip : onLine i p) (iq : onLine i q)
    (jp : onLine j p) (jq : onLine j q) : i = j := by
  have a : p none ≠ q none := by
    intro e
    apply ne
    funext u
    cases u with
    | none => exact e
    | some u => rw [ip u,iq u,e]
  have t (u) := hits a ((ip u).symm.trans (jp u)) ((iq u).symm.trans (jq u))
  exact Prod.ext (funext fun u => (t u).1) (funext fun u => (t u).2)

variable [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra

def geom (d : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2] :=
  letI := Module.Finite.trans (R := ZMod 2) K ((Pt d K → K) ⧸ space d K)
  represented (ZMod 2) (point (space d K))

theorem promote {X} (h : LinearIndepOn K (point (space d K)) X) : (geom d K).Indep X := by
  let _ := Module.Finite.trans (R := ZMod 2) K ((Pt d K → K) ⧸ space d K)
  apply linear_iff.mpr
  apply LinearIndependent.restrict_scalars _ h.linearIndependent
  simpa only [Algebra.smul_def,mul_one] using (algebraMap (ZMod 2) K).injective

theorem pair (l : 2 * finrank K (space d K) ≤ Fintype.card (Pt d K)) :
    ∃ X Y, (geom d K).Indep X ∧ (geom d K).Indep Y ∧ X ∪ Y = univ := by
  obtain ⟨X,Y,x,y,u⟩ := half (invariant d K) l
  exact ⟨X,Y,promote (linear_iff.mp x),promote (linear_iff.mp y),u⟩

theorem binary (d : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (v : Pt d K → V),
        ∀ X, (geom d K).Indep X ↔ LinearIndepOn (ZMod 2) v X := by
  let _ := Module.Finite.trans (R := ZMod 2) K ((Pt d K → K) ⧸ space d K)
  exact ⟨_,inferInstance,inferInstance,point (space d K),fun _ => linear_iff⟩

theorem dependent (i : Index d K) : ¬(geom d K).Indep {p | onLine i p} := by
  let _ := Module.Finite.trans (R := ZMod 2) K ((Pt d K → K) ⧸ space d K)
  intro a
  have g := criterion.mp (linear_iff.mp a)
  let x : Pt d K := fun j => j.elim 0 i.2
  have t : onLine i x := by intro j; simp [x]
  let f := fun p => if onLine i p then (1 : ZMod 2) else 0
  have z : ∀ p, p ∉ {p | onLine i p} → f p = 0 := by
    intro p h
    exact ite_eq_right h
  have u : ∑ p, f p • point (space d K) p = 0 := by
    have e : ∀ p, f p • point (space d K) p = line i p • point (space d K) p := by
      intro p
      by_cases b : onLine i p <;> simp [f,line,b]
    simp_rw [e]
    rw [combine,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact subset_span (mem_range_self i)
  simpa [f,t] using g f z u x

theorem witness (i : Index d K) :
    ∃ C, (geom d K).IsCircuit C ∧ ∀ p ∈ C, onLine i p := by
  have a : (geom d K).Dep {p | onLine i p} :=
    ⟨dependent i,show {p | onLine i p} ⊆ univ from subset_univ _⟩
  obtain ⟨C,u,v⟩ := a.exists_isCircuit_subset
  exact ⟨C,v,fun _ h => u h⟩

def Covers {E : Type} (M : Matroid E) (R : Set (E × E)) :=
  ∀ C, M.IsCircuit C → ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ (p,q) ∈ R

theorem edges (hd : 1 ≤ d) {R : Set (Pt d K × Pt d K)} (h : Covers (geom d K) R) :
    (Fintype.card K)^(d-1) * Fintype.card (Pt d K) ≤ R.ncard := by
  have a (i : Index d K) : ∃ x : R, x.val.1 ≠ x.val.2 ∧
      onLine i x.val.1 ∧ onLine i x.val.2 := by
    obtain ⟨C,u,v⟩ := witness i
    obtain ⟨p,g,q,w,e,z⟩ := h C u
    exact ⟨⟨(p,q),z⟩,e,v _ g,v _ w⟩
  choose f hf using a
  have inj : Function.Injective f := by
    intro i j eq
    have u := hf i
    rw [eq] at u
    exact unique u.1 u.2.1 u.2.2 (hf j).2.1 (hf j).2.2
  rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  have g := Fintype.card_le_of_injective f inj
  simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add] at g
  simpa only [Pt,Axis,Fintype.card_option,Fintype.card_fin,Fintype.card_fun,←pow_add,
    show d-1+(d+1)=d+d by omega] using g
