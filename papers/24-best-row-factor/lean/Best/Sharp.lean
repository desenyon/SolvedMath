module
public import Best.Reduction
public import Mathlib.Tactic.FinCases
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {k : ℕ}

theorem mass_ones (π : Order k) (j : Fin k) :
    mass (fun _ => (1:ℝ)) π j = ↑((π j).rev.val+1) := by
  have he : (tail π j).image π = Ici (π j) := by
    ext u
    rw [mem_image,mem_Ici]
    exact ⟨by rintro ⟨t,ht,rfl⟩; exact (in_tail _ _ _).mp ht,
      fun h => ⟨π.symm u,by simpa using h,apply_symm_apply _ _⟩⟩
  have hc := card_image_of_injective (tail π j) π.injective
  rw [he,Fin.card_Ici] at hc
  have hr : (tail π j).card = (π j).rev.val+1 := by rw [Fin.val_rev]; omega
  simp [mass,hr]

theorem prod_mass_ones (π : Order k) :
    ∏ i, mass (fun _ => (1:ℝ)) π i = ↑(Nat.factorial k) := by
  simp_rw [mass_ones]
  rw [←prod_range_add_one_eq_factorial,← Fin.prod_univ_eq_prod_range,Nat.cast_prod]
  exact Fintype.prod_equiv (π.trans Fin.revPerm) _ _ fun _ => rfl

theorem sum_U_zero (k : ℕ) :
    ∑ j : Fin k, U (fun _ => 0) j = log (Nat.factorial k) := by
  unfold U
  simp only [exp_zero]
  rw [← avg_sum univ (fun π j => log (mass (fun _ => (1:ℝ)) π j))]
  refine Eq.trans ?_ (avg_const (I:=Order k) (log (Nat.factorial k)))
  congr 1; funext π
  rw [←log_prod (fun i _ => (mass_pos (fun _ => one_pos) π i).ne'),prod_mass_ones]

theorem uniform_power {a : Fin k → ℝ} (ha : ∀ t, 0 < a t) (hu : ¬varied a) (i : Fin k) :
    R a ^ k = ↑(Nat.factorial k) * (a i)^k := by
  have hn : Nonempty (Fin k) := ⟨i⟩
  let y := fun _ : Fin k => (0:ℝ)
  have hsame (j : Fin k) : U y j = U y i := by
    have he := U_pair y (i:=i) (j:=j) le_rfl
    linarith
  have he (j : Fin k) : a j = a i := by by_contra h; exact hu ⟨j,i,h⟩
  have hb : balanced a y (log (a i) + U y i) := by
    intro j; rw [he j,hsame]; simp [y]
  have hs : (k:ℝ) * U y i = log (Nat.factorial k) := by
    have h : ∑ j : Fin k, U y j = log (Nat.factorial k) := sum_U_zero k
    simp only [hsame,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h
  rw [balanced_R hb,←exp_nat_mul,mul_add,hs,exp_add,exp_nat_mul,exp_log (ha i),
    exp_log (by exact_mod_cast Nat.factorial_pos k),mul_comm]

theorem uniform_lower {a : Fin k → ℝ} (ha : ∀ t, 0 < a t)
    (hu : ¬varied a) (i : Fin k) {N : Factor} (hn : Valid N) :
    R a ≤ N k a := by
  have he (j : Fin k) : a j = a i := by by_contra h; exact hu ⟨j,i,h⟩
  let A : Mat k := fun _ => a
  have hp : perm A = ↑(Nat.factorial k) * (a i)^k := by
    unfold perm weight A
    simp only [he,prod_const,card_univ,Fintype.card_fin,sum_const,Fintype.card_perm,nsmul_eq_mul]
  have h := hn.2.2 k A (fun _ j => (ha j).le)
  rw [hp,←uniform_power ha hu i] at h
  apply (pow_le_pow_iff_left₀ (show 0 ≤ R a from (exp_pos _).le) (hn.1 _ _ (fun j => (ha j).le))
    (show k ≠ 0 by have := i.isLt; omega)).mp
  simpa [A] using h

theorem two_orders : (univ : Finset (Order 2)) = {1,swap 0 1} := by
  have h : (1:Order 2) ≠ swap 0 1 := by
    intro e
    have h0 := DFunLike.congr_fun e 0
    simp at h0
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_pair h,card_univ,Fintype.card_perm,Fintype.card_fin]
  decide

theorem U_two (x : Fin 2 → ℝ) (i : Fin 2) :
    U x i = (log (exp (x 0) + exp (x 1)) + x i)/2 := by
  unfold U avg
  rw [two_orders,sum_pair (by intro h; have h0 := DFunLike.congr_fun h (0:Fin 2); simp at h0),
     Fintype.card_perm,Fintype.card_fin]
  have hs (π : Order 2) (j : Fin 2) : mass (fun t => exp (x t)) π j =
      (if π j ≤ π 0 then exp (x 0) else 0) + (if π j ≤ π 1 then exp (x 1) else 0) := by
    unfold mass tail; rw [sum_filter,Fin.sum_univ_two]
  simp_rw [hs]
  fin_cases i <;> simp [Nat.factorial,add_comm]

theorem pair_power {a : Fin 2 → ℝ} (ha : ∀ t, 0 < a t) :
    R a ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  let y := fun i => 2 * log (a i)
  have he (i) : exp (y i) = a i ^ 2 := by unfold y; rw [two_mul,exp_add,exp_log (ha i),sq]
  have hb : balanced a y (log (a 0 ^ 2 + a 1 ^ 2)/2) := by
    intro j; rw [U_two,he,he]
    unfold y; ring
  rw [balanced_R hb,sq,←exp_add,add_halves]
  exact exp_log (by have := ha 0; positivity)

theorem pair_lower {a : Fin 2 → ℝ} (ha : ∀ t, 0 < a t) {N : Factor} (hn : Valid N) :
    R a ≤ N 2 a := by
  let f := swap (0:Fin 2) 1
  let A : Mat 2 := fun i j => if i = 0 then a j else a (f j)
  have h1 : Pad a (A 1) := by
    refine ⟨f.toEmbedding,fun i => ?_,fun j _ => f.surjective j⟩
    simp [A,f]
  have h0 : A 0 = a := by funext j; simp [A]
  have h := hn.2.2 2 A (by intro i j; unfold A; split <;> exact (ha _).le)
  rw [Fin.prod_univ_two,h0,←hn.2.1 (fun i => (ha i).le) h1,←sq] at h
  have hp : perm A = a 0 ^ 2 + a 1 ^ 2 := by
    unfold perm
    rw [two_orders,sum_pair (by intro e; have he := DFunLike.congr_fun e (0:Fin 2); simp at he)]
    simp [weight,A,f,Fin.prod_univ_two,sq]
  rw [hp,←pair_power ha] at h
  exact (pow_le_pow_iff_left₀ (show 0 ≤ R a from (exp_pos _).le)
    (hn.1 _ _ (fun j => (ha j).le)) (by decide : 2 ≠ (0:ℕ))).mp h

end Best
