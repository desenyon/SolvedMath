module
public import M.Survive

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum
open scoped ComplexConjugate

theorem linear_product {K : Type} (T : Finset K) (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (1 + ∑ i ∈ T, f i) ≤ ∏ i ∈ T, (1+f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have nn : 0 ≤ ∑ i ∈ T, f i := sum_nonneg fun i _ => hf i
    exact le_trans (by nlinarith [mul_nonneg (hf a) nn])
      (mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+f a by linarith [hf a]))

variable {n l : ℕ}

theorem height_le (n : ℕ) (s : Rings l) : height n l s.val ^ 2 ≤ n := by
  obtain ⟨hs,sl⟩ := bounds s
  have h := height_sq n l hs
  have t : (1:ℝ) ≤ tri s.val := by exact_mod_cast tri_pos hs
  have u : axis l s.val ≤ 1 := sub_le_self _
    (by unfold drop; positivity)
  have a : axis l s.val ^ 2 ≤ 1 := pow_le_one₀ (axis_pos hs sl).le u
  calc
    _ ≤ (tri s.val:ℝ)*height n l s.val ^ 2 := le_mul_of_one_le_left (sq_nonneg _) t
    _ = _ := h
    _ ≤ ↑(n - tri s.val) := mul_le_of_le_one_right (by positivity) a
    _ ≤ _ := Nat.cast_le.mpr (Nat.sub_le _ _)

def missedCount (x : State n l) (s : Rings l) : ℝ :=
  ((count (layer x s) 1+count (layer x s) 2 : ℕ):ℝ)

theorem loss_nn (x : State n l) : 0 ≤ loss x :=
  sum_nonneg fun _ _ => by positivity

theorem loss_le (h : Scale n l) (x : State n l) :
    loss x ≤ ∏ s, (1 + missedCount x s) := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  refine le_trans ?_ (linear_product univ (missedCount x) (by intro s; unfold missedCount; positivity))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine sum_le_sum fun s _ => (div_le_iff₀ np).mpr ?_
  exact mul_le_mul_of_nonneg_left (height_le n s) (by positivity)

theorem norm_row {z : ℂ} (hz : ‖z‖ = 1) (h : ℝ) (hh : 0 ≤ h) (d : D) :
    ‖row z h d‖ = if d = 2 then h else 1 := by
  fin_cases d <;> simp [row,hz,abs_of_nonneg hh]

theorem norm_word (x : State n l) (e : rim x = (fun _ => 0)) :
    ‖word (array n l) x‖ = ∏ s, height n l s.val ^ count (layer x s) 2 := by
  have hn (i : Idx n l) : 0 ≤ level i := by
    rcases i with i|⟨s,j⟩
    · exact le_rfl
    · exact height_nn n (bounds s).1 (bounds s).2
  rw [word,norm_prod,Fintype.prod_sum_type,Fintype.prod_sigma]
  have a (i : Fin (n-tri l)) : x (inl i) = 0 := congrFun e i
  simp only [array,norm_row (phase_unit _) _ (hn _),a,show (0:D) ≠ 2 by decide,
    ↓reduceIte,prod_const_one,one_mul]
  apply prod_congr rfl
  intro s _
  change ∏ j : Fin s.val, (if layer x s j = 2 then height n l s.val else 1) = _
  rw [prod_ite,prod_const,prod_const_one,mul_one,count_card,Fintype.card_subtype]

theorem toll_total (hl : 1 ≤ l) :
    ∑ y : Body l → D, ∏ s : Rings l, toll l (fun i => y ⟨s,i⟩) ≤ reserve := by
  let f := fun (s : Rings l) (u : Fin s.val → D) => toll l u
  have e : (∑ y : Body l → D, ∏ s : Rings l, toll l (fun i => y ⟨s,i⟩)) =
      ∏ s, ∑ x, f s x := by
    rw [Fintype.prod_sum f]
    exact Fintype.sum_equiv (piCurry (β:=fun s : Rings l => Fin s.val) (fun _ _ => D))
      _ _ fun _ => rfl
  rw [e]
  refine le_trans ?_ (reserve_bound hl)
  rw [←prod_coe_sort (Icc 1 l)]
  exact prod_le_prod₀ (fun s _ => sum_nonneg fun _ _ => toll_nn (bounds s).1 (bounds s).2 _)
    (fun s _ => toll_sum (bounds s).1 (bounds s).2)

end Remainder
