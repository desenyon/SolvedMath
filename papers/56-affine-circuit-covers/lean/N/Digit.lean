module
public import N.Low

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical

def last (b : ℕ) (z : 0 < b) : Fin b := ⟨b-1,by omega⟩
abbrev Digit (d b : ℕ) (z : 0 < b) :=
  {v : Axis d → Fin b // ¬v = fun _ => last b z}

variable {K : Type} [Field K] {d b : ℕ} {z : 0 < b}

theorem number (d b : ℕ) (z : 0 < b) :
    Fintype.card (Digit d b z) = b^(d+1)-1 := by
  unfold Digit
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  simp [Axis,Fintype.card_option]

def residue (k : Powers d) (z : 0 < b) (i : Axis d) : Fin b :=
  ⟨k i % b,Nat.mod_lt _ z⟩

theorem avoid (g : d+1 < b) {k : Powers d} (h : weight k ≤ d*b) (z : 0 < b) :
    ¬residue k z = fun _ => last b z := by
  intro w
  have t (i : Axis d) : b-1 ≤ k i := by
    have a : k i % b = b-1 := congrArg Fin.val (congrFun w i)
    exact a ▸ Nat.mod_le _ _
  have u : (d+1)*(b-1) ≤ weight k := by
    simpa [Axis,Fintype.card_option,weight] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => t i)
  have y := u.trans h
  rw [Nat.mul_sub,Nat.mul_one,add_mul,one_mul] at y
  omega

theorem reduce {k : Powers d} (h : weight k ≤ d*b) (z : 0 < b) :
    weight (fun i => k i / b : Powers d) ≤ d := by
  apply Nat.le_of_mul_le_mul_left _ z
  rw [weight,Finset.mul_sum,mul_comm b d]
  exact le_trans (Finset.sum_le_sum (fun i _ => Nat.mul_div_le (k i) b)) h

def piece (K : Type) [Field K] (r : Digit d b z) : Pt d K → K :=
  mono K fun i => (r.val i).val

theorem split (g : d+1 < b) {k : Powers d} (h : weight k ≤ d*b) (z : 0 < b) :
    mono K k = piece K (d := d) (z := z) ⟨residue k z,avoid g h z⟩ *
      (mono K (fun i => k i / b : Powers d))^b := by
  ext p
  simp only [piece,mono,residue,Pi.mul_apply,Pi.pow_apply,←Finset.prod_pow,
    ←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←pow_mul,←pow_add,mul_comm (k i / b),Nat.mod_add_div]

theorem init (K : Type) [Field K] (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → Pt d K → K),
      Fintype.card ι = (d+1)^(d+1) ∧
      ∀ k : Powers d, weight k ≤ d → mono K k ∈ span K (range w) := by
  refine ⟨Axis d → Fin (d+1),inferInstance,fun a => mono K (fun i => (a i).val),
    by simp [Axis,Fintype.card_option],?_⟩
  intro k h
  have l (i) : k i ≤ d :=
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  exact subset_span ⟨fun i => ⟨k i,Nat.lt_succ_of_le (l i)⟩,rfl⟩
