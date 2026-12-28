module
public import N.Carry

@[expose] public section
noncomputable section
namespace Lines
open Set Module Submodule
open scoped Classical

abbrev Index (d : ℕ) (K : Type) := (Fin d → K) × (Fin d → K)
variable {K : Type} [Field K] {d : ℕ}

def onLine (j : Index d K) (p : Pt d K) : Prop :=
  ∀ i, p (some i) = j.1 i * p none + j.2 i

def line (j : Index d K) : Pt d K → K := fun p => if onLine j p then 1 else 0

def space (d : ℕ) (K : Type) [Field K] := span K (range (line (K := K) (d := d)))

theorem invariant (d : ℕ) (K : Type) [Field K] [Fintype K] :
    Invariant (space d K) := by
  intro t f hf
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨⟨a,b⟩,rfl⟩ := h
    apply subset_span
    refine ⟨(a,fun i => b i + t (some i) - a i*t none),?_⟩
    ext p
    have s : ∀ x y a b c u : K, y = a*x+(b+c-a*u) ↔ y-c = a*(x-u)+b := by
      intro x y a b c u
      rw [sub_eq_iff_eq_add]
      ring_nf
    simp only [line,onLine,Pi.sub_apply,s]
    split
    · symm; exact ite_eq_left (by assumption)
    symm; exact ite_eq_right (by assumption)
  | zero => exact zero_mem _
  | add f g _ _ a b => exact add_mem a b
  | smul r f _ a => exact smul_mem _ r a

theorem expand {n : ℕ} (U : Submodule K (Pt d K → K))
    (h : ∀ f, low d f → f^n ∈ U) (j : Index d K) (S : Finset (Fin d))
    {m : ℕ} {g : Pt d K → K} (a : low m g) (l : S.card + m ≤ d) :
    g^n * ∏ i ∈ S, (1 - form i (j.1 i) (j.2 i)^n) ∈ U := by
  induction S using Finset.induction_on generalizing g m with
  | empty =>
    rw [Finset.prod_empty,mul_one]
    apply h
    exact span_mono (image_mono (fun _ u => Nat.le_trans u
      (show m ≤ d from by simpa using l))) a
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at l
    rw [Finset.prod_insert hi,←mul_assoc,mul_sub,mul_one,sub_mul,←mul_pow]
    exact U.sub_mem (ih a (by omega)) (ih (low_mul a (low_form _ _ _)) (by omega))

variable [Fintype K]

theorem indicator (j : Index d K) :
    line j = ∏ i, (1 - form i (j.1 i) (j.2 i)^(Fintype.card K-1)) := by
  ext p
  rw [line,Finset.prod_apply]
  have z : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  have e (i) : form i (j.1 i) (j.2 i) p = 0 ↔ p (some i) = j.1 i * p none + j.2 i := by
    rw [form,sub_eq_zero,sub_eq_iff_eq_add,add_comm]
  by_cases t : onLine j p
  · rw [ite_eq_left t]
    symm
    apply Finset.prod_eq_one
    intro i _
    simp [(e i).mpr (t i),z]
  rw [ite_eq_right t]
  unfold onLine at t
  push Not at t
  obtain ⟨i,t⟩ := t
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have w := mt (e i).mp t
  simp [FiniteField.pow_card_sub_one_eq_one _ w]

theorem cost [CharP K 2] {s : ℕ} (c : Fintype.card K = (radix d)^s) :
    finrank K (space d K) ≤ (d+1)^(d+1) * ((radix d)^(d+1)-1)^s := by
  obtain ⟨ι,fi,w,u,p⟩ := compress K d _ rfl s
  have g (f : Pt d K → K) (h : low d f) :
      f^(Fintype.card K-1) ∈ span K (range w) := by
    have v := p f h 0 (by simp [weight])
    rw [show mono K (0 : Powers d) = 1 by ext; simp [mono],one_mul] at v
    rw [c]
    exact v
  have x : space d K ≤ span K (range w) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [indicator]
    simpa using expand _ g j Finset.univ (low_one (n := 0)) (by simp)
  exact (Submodule.finrank_mono x).trans ((finrank_range_le_card (R := K) w).trans_eq u)
