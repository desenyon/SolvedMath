module
public import N.Order

@[expose] public section
noncomputable section
namespace Binary
open Module Submodule Finset
open scoped Classical

variable {d t : ℕ}

def smallSets (d t : ℕ) : Finset (Finset (Fin d)) :=
  univ.powerset.filter fun I => I.card ≤ t

def mon (I : Finset (Fin d)) : Space d → F := fun x => ∏ i ∈ I, x i

def poly (d t : ℕ) := span F (mon '' (smallSets d t : Set (Finset (Fin d))))

theorem mon_mem {I : Finset (Fin d)} (h : I.card ≤ t) : mon I ∈ poly d t :=
  subset_span ⟨I,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩,rfl⟩

theorem poly_mono : poly d t ≤ poly d (t+1) := by
  apply span_le.mpr
  rintro _ ⟨I,hI,rfl⟩
  exact mon_mem (Nat.le_succ_of_le (mem_filter.mp hI).2)

theorem mon_step (I : Finset (Fin d)) (i : Fin d) :
    (fun x : Space d => x i * mon I x) = mon (insert i I) := by
  ext x
  by_cases h : i ∈ I
  · rw [insert_eq_of_mem h]
    rcases two_values (x i) with a|a
    · have z : mon I x = 0 := prod_eq_zero h a
      rw [z,mul_zero]
    rw [a,one_mul]
  simp [mon,prod_insert h]

theorem mul_linear (L : Space d →ₗ[F] F) {p : Space d → F} (hp : p ∈ poly d t) :
    (fun x => L x * p x) ∈ poly d (t+1) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨I,hI,rfl⟩ := h
    have q : I.card ≤ t := (mem_filter.mp hI).2
    have e : (fun x => L x * mon I x) =
        ∑ i, L (Pi.single i 1) • mon (insert i I) := by
      funext x
      have a : ∑ i, x i • (Pi.single i 1 : Space d) = x := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      have b : L x = ∑ i, x i * L (Pi.single i 1) := by
        conv_lhs => rw [← a]
        simp [map_sum]
      rw [b,sum_mul,Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      rw [← mon_step,Pi.smul_apply,smul_eq_mul,mul_comm (x i),mul_assoc]
    rw [e]
    exact sum_mem fun i _ => smul_mem _ _ (mon_mem ((card_insert_le _ _).trans (Nat.succ_le_succ q)))
  | zero => simp only [Pi.zero_apply,mul_zero];exact zero_mem _
  | add p q _ _ a b =>
    simpa only [Pi.add_apply,mul_add,Pi.add_def] using add_mem a b
  | smul c p _ h =>
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.smul_def,mul_left_comm] using
      smul_mem (poly d (t+1)) c h

theorem mul_factor (L : Space d →ₗ[F] F) {p : Space d → F} (hp : p ∈ poly d t) :
    (fun x => (1-L x) * p x) ∈ poly d (t+1) := by
  simpa only [sub_mul,one_mul,Pi.sub_def] using
    (poly d (t+1)).sub_mem (poly_mono hp) (mul_linear L hp)

theorem flat_poly {ι : Type} (s : Finset ι) (L : ι → Space d →ₗ[F] F)
    (u : s.card ≤ t) : (fun x => ∏ i ∈ s, (1-L i x)) ∈ poly d t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simpa only [prod_empty,show mon (∅ : Finset (Fin d)) = fun _ => 1 by funext x; simp [mon]] using (mon_mem (I:=(∅ : Finset (Fin d))) (t:=t) (by simp))
  | @insert i s h ih =>
    rw [card_insert_of_notMem h] at u
    cases t with
    | zero => omega
    | succ t =>
      simpa only [prod_insert h] using mul_factor (L i) (ih (Nat.le_of_succ_le_succ u))

theorem poly_dim (d t : ℕ) : finrank F (poly d t) ≤ (smallSets d t).card := by
  let s : Set (Finset (Fin d)) := ↑(smallSets d t)
  have a := finrank_span_le_card (R:=F) (mon '' s)
  rw [← Set.ncard_eq_toFinset_card'] at a
  exact a.trans ((Set.ncard_image_le (s:=s) (f:=mon)).trans_eq (Set.ncard_coe_finset _))
