module
public import Higher.Word
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section
namespace Higher
open Finset
abbrev Letter := Option ℕ
abbrev Counts := Mass Letter

def delta (i : ℕ) : Counts := fun f => f (some i) - f none

def base (m : ℕ) : Counts := fun f => (m:ℤ)*f none

def carry {L : ℕ} (i : Fin L) : Counts :=
  delta i + delta i + delta (i.val+1)

def triples {L : ℕ} : List (Fin L) → List Letter
  | [] => []
  | i::l => some i.val :: some i.val :: some (i.val+1) :: triples l

variable {L D : ℕ}

theorem triples_length (l : List (Fin L)) : (triples l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [triples,List.length_cons,ih];omega

theorem triples_eval (l : List (Fin L)) (f : Letter → ℤ) :
    ((triples l).map f).sum = (l.map carry).sum f + ((3*l.length : ℕ):ℤ)*f none := by
  induction l with
  | nil => simp [triples]
  | cons i l ih =>
    simp only [triples,List.length_cons,List.map_cons,List.sum_cons,Pi.add_apply,ih,
      carry,delta,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem realize (l : List (Fin L)) (hl : l.length ≤ D) :
    ∃ y : Fin (3*D) → Letter, stat y = (l.map carry).sum + base (3*D) := by
  let w := triples l ++ List.replicate (3*D-3*l.length) (none : Letter)
  have hw : w.length = 3*D := by
    simp only [w,List.length_append,triples_length,List.length_replicate]
    omega
  let e : Fin (3*D) ≃ Fin w.length := finCongr hw.symm
  refine ⟨fun i => w.get (e i),?_⟩
  ext f
  change ∑ i, (f ∘ w.get) (e i) = _
  rw [Equiv.sum_comp e,← Fin.sum_ofFn,← List.map_ofFn,List.ofFn_get]
  simp only [w,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    nsmul_eq_mul,triples_eval,Pi.add_apply,base,Nat.cast_sub (by omega : 3*l.length ≤ 3*D)]
  ring

theorem chain (i : ℕ) (hi : i ≤ L) :
    delta i - (-2:ℤ)^i • delta 0 ∈ AddSubgroup.closure (Set.range (@carry L)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let H := AddSubgroup.closure (Set.range (@carry L))
    have ht : carry (⟨i,hi⟩ : Fin L) ∈ H := AddSubgroup.subset_closure (Set.mem_range_self _)
    have he : delta (i+1) - (-2:ℤ)^(i+1) • delta 0 =
        carry (⟨i,hi⟩ : Fin L) - ((delta i - (-2:ℤ)^i • delta 0) +
          (delta i - (-2:ℤ)^i • delta 0)) := by
      ext f
      simp only [carry,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,pow_succ]
      ring
    rw [he]
    exact H.sub_mem ht (H.add_mem (ih (by omega)) (ih (by omega)))

theorem forced {p : Counts → ℤ} (hp : Low D p)
    (hz : ∀ l : List (Fin L), l.length ≤ D → p ((l.map carry).sum + base (3*D)) = 0) :
    (-2:ℤ)^L ∣ p (stat (fun _ : Fin (3*D) => some L)) := by
  let z := (3*D) • (delta L - (-2:ℤ)^L • delta 0)
  have hmem : z ∈ AddSubgroup.closure (Set.range (@carry L)) :=
    AddSubgroup.nsmul_mem _ (chain L le_rfl) _
  have hvan : p (z + base (3*D)) = 0 := (hp.translate _).extend carry hz hmem
  apply Int.modEq_zero_iff_dvd.mp
  rw [← hvan]
  apply hp.modular
  intro f
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((3*D:ℕ):ℤ) * delta 0 f,?_⟩
  simp only [stat,sum_const,card_univ,Fintype.card_fin,z,Pi.add_apply,Pi.smul_apply,
    Pi.sub_apply,base,delta]
  simp only [nsmul_eq_mul,smul_eq_mul]
  ring

theorem strip {a : ℤ} {m : ℕ} (ha : a ≠ 0) (h : (-2:ℤ)^L ∣ (m.factorial:ℤ)*a) :
    2^(L-m) ∣ a.natAbs := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at h'
  change 2^L ∣ m.factorial * a.natAbs at h'
  have hn := Int.natAbs_ne_zero.mpr ha
  have he := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.factorial_ne_zero m) hn)).mp h'
  rw [Nat.factorization_mul (Nat.factorial_ne_zero m) hn, Finsupp.add_apply] at he
  have hb : m.factorial.factorization 2 ≤ m := by
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two m
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)

end Higher
