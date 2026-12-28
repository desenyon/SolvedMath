module
public import E.Entropy

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {X I : Type} [Fintype X] {F : Type} [Field F] [Fintype F] {m n : ℕ}

theorem sum_charge (s : Finset I) (P : X → Prop) (Q : I → X → Prop) (c : ℝ)
    (e : ∀ x, P x → ∃ i ∈ s, Q i x)
    (h : ∀ i ∈ s, av (fun x => ind (Q i x)) ≤ c) :
    av (fun x => ind (P x)) ≤ (#s:ℝ)*c := by
  have r (x : X) : ind (P x) ≤ ∑ i ∈ s, ind (Q i x) := by
    by_cases g : P x
    · obtain ⟨i,a,b⟩ := e x g
      exact (ind_mono (fun _ => b)).trans
        (single_le_sum (f:=fun i => ind (Q i x)) (fun _ _ => ind_nonneg _) a)
    rw [no g]
    exact sum_nonneg fun _ _ => ind_nonneg _
  apply (av_le r).trans
  rw [av,sum_comm,div_eq_mul_inv,sum_mul]
  simp only [← div_eq_mul_inv]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]

theorem vec_size (F : Type) [Field F] [Fintype F] (n : ℕ) :
    size (V F n) = size F ^ n := by simp [size,V]

theorem live_cost (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    av (fun W : Arr F n m => ind (¬Live W)) ≤ (n:ℝ) * (1/size F ^ m) := by
  rw [← vec_size,← show (#(univ : Finset (Fin n)) : ℝ) = (n:ℝ) by simp]
  apply sum_charge (univ : Finset (Fin n)) (fun W : Arr F n m => ¬Live W) (fun i W => tr W i = 0)
  · intro W e
    unfold Live at e
    push Not at e
    obtain ⟨i,g⟩ := e
    exact ⟨i,mem_univ _,funext g⟩
  intro i _
  apply le_of_eq
  rw [av_tr (fun A : Arr F m n => ind (A i = 0))]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [av_perm (swap 0 i)]
    simp only [swap_apply_right,av_cons (n:=n),add_zero,av_const,av_one]

theorem weak_cost (odd : (2:F) ≠ 0) {δ : ℝ} (s : SmallWeight F δ) (n : ℕ) :
    weakRate F n δ ≤ ((n:ℝ)+2) * (1/size F^(n+1)) +
      ((baseS^2)^(n+2) * (baseS^2)^(n+1)) *
      ((1/size F^(n+1)) * (beta F (n+1) n + Real.sqrt (squareCost F n))) := by
  let R := fun W : Arr F (n+2) (n+1) => Bad W ∧ Live W ∧ Weak W δ
  have b : weakRate F n δ ≤ av (fun W : Arr F (n+2) (n+1) => ind (¬Live W)) + av (fun W => ind (R W)) := by
    rw [weakRate,← av_add]
    apply av_le
    intro W
    by_cases h : Live W
    · simp [R,h]
    rw [yes h]
    exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
  apply b.trans
  apply add_le_add
  · simpa using live_cost F (n+2) (n+1)
  let S := (lightSet F (n+2) δ).erase 0
  let U := lightSet F (n+1) δ
  have y : (#(S ×ˢ U):ℝ) ≤ (baseS^2)^(n+2)*(baseS^2)^(n+1) := by
    rw [card_product,Nat.cast_mul]
    have f : (#S : ℝ) ≤ (#(lightSet F (n+2) δ) : ℝ) := by unfold S;exact_mod_cast card_erase_le
    exact mul_le_mul (f.trans (s.2.2 _ (by omega))) (s.2.2 _ (by omega)) (by positivity)
      (by positivity)
  have p := size_pos F
  apply le_trans _ (mul_le_mul_of_nonneg_right y (mul_nonneg (by positivity)
    (add_nonneg (beta_nonneg _ _ _) (Real.sqrt_nonneg _))))
  apply sum_charge (S ×ˢ U) R (fun t W => Bad W ∧ Live W ∧ combination t.1 W = t.2)
  · rintro W ⟨b,l,a,ne,w,h⟩
    exact ⟨(a,combination a W),mem_product.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr
      ⟨mem_univ _,w⟩⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩,b,l,rfl⟩
  intro t ht
  rw [← vec_size]
  exact rel_bound odd _ (mem_erase.mp (mem_product.mp ht).1).1 _
