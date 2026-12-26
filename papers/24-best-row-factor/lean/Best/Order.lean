module
public import Best.Factor
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {I : Type} [Fintype I] [LinearOrder I] {k : ℕ}

omit [Fintype I] in
theorem rank_perm {f : Fin k → I} (h : Function.Injective f) :
    ∃ ρ : Perm (Fin k), ∀ i j, f i ≤ f j ↔ ρ i ≤ ρ j := by
  classical
  have hcard : Fintype.card (Set.range f) = k := (Set.card_range_of_injective h).trans
    (Fintype.card_fin k)
  let o := Fintype.orderIsoFinOfCardEq _ hcard
  exact ⟨(ofInjective f h).trans o.symm.toEquiv,fun i j =>
    (o.symm.le_iff_le (x:=ofInjective f h i) (y:=ofInjective f h j)).symm⟩

theorem order_avg {f : Fin k → I} (hf : Function.Injective f)
    (v : Perm I → ℝ) (w : Perm (Fin k) → ℝ)
    (hv : ∀ π ρ, (∀ i j, π (f i) ≤ π (f j) ↔ ρ i ≤ ρ j) → v π = w ρ) :
    avg v = avg w := by
  classical
  let e := ofInjective f hf
  let g := fun (π : Perm I) (σ : Perm (Fin k)) => v (π * σ.extendDomain e)
  have hs (π : Perm I) : avg (g π) = avg w := by
    obtain ⟨ρ,hρ⟩ := rank_perm (π.injective.comp hf)
    refine avg_equiv (Equiv.mulLeft ρ) _ _ ?_
    intro σ
    apply hv
    intro i j
    have he (i : Fin k) : σ.extendDomain e (f i) = f (σ i) :=
      Perm.extendDomain_apply_image σ e i
    simp only [Perm.mul_apply,he]
    exact hρ (σ i) (σ j)
  have ht := avg_comm g
  simp_rw [hs,avg_const] at ht
  rw [ht]
  exact (show avg (fun σ : Perm (Fin k) => avg (fun π => g π σ)) = avg v by
    unfold g
    simp_rw [avg_perm,avg_const]).symm

theorem avg_term {f : Fin k → I} (hf : Function.Injective f)
    (x : Fin k → ℝ) (t : Fin k) :
    avg (fun π : Perm I => log (∑ u : Fin k with π (f t) ≤ π (f u), exp (x u))) =
      U x t := by
  apply order_avg hf _ (term x t)
  intro π ρ h
  unfold term mass tail
  simp_rw [h]

def lastTwo (s : Finset I) (i j : I) (π : Perm I) :=
  π i < π j ∧ ∀ v ∈ s, v ≠ i → v ≠ j → π v < π i

omit [Fintype I] in
theorem move_last {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (π : Perm I) : ∃ a ∈ s, ∃ b ∈ s, lastTwo s i j (π * swap j a * swap i b) := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image s π ⟨i,hi⟩
  let ρ := π * swap j a
  have top (u : I) (hu : u ∈ s) (huj : u ≠ j) : ρ u < ρ j := by
    refine lt_of_le_of_ne ?_ (ρ.injective.ne huj)
    simp only [ρ,Perm.mul_apply,swap_apply_left]
    apply hmax
    by_cases e : u = a
    · simp [e,hj]
    · rwa [swap_apply_of_ne_of_ne huj e]
  obtain ⟨b,hb,hmax'⟩ := exists_max_image (s.erase j) ρ ⟨i,mem_erase.mpr ⟨hne,hi⟩⟩
  obtain ⟨hbj,hbs⟩ := mem_erase.mp hb
  refine ⟨a,ha,b,hbs,?_,?_⟩
  · change (ρ * swap i b) i < (ρ * swap i b) j
    simp only [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hne.symm hbj.symm]
    exact top b hbs hbj
  · intro v hv hvi hvj
    refine lt_of_le_of_ne ?_ ((ρ * swap i b).injective.ne hvi)
    change (ρ * swap i b) v ≤ (ρ * swap i b) i
    simp only [Perm.mul_apply,swap_apply_left]
    apply hmax'
    by_cases e : v = b
    · rw [e,swap_apply_right]; exact mem_erase.mpr ⟨hne,hi⟩
    · rw [swap_apply_of_ne_of_ne hvi e]; exact mem_erase.mpr ⟨hvj,hv⟩

theorem last_cost {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (g : Perm I → ℝ) (hg : ∀ π, 0 ≤ g π) {c : ℝ}
    (hc : ∀ π, lastTwo s i j π → c ≤ g π) :
    c ≤ s.card * (s.card * avg g) := by
  have hπ (π : Perm I) :
      c ≤ ∑ a ∈ s, ∑ b ∈ s, g (π * swap j a * swap i b) := by
    obtain ⟨a,ha,b,hb,he⟩ := move_last hi hj hne π
    exact ((hc _ he).trans (single_le_sum (f:=fun b => g (π * swap j a * swap i b))
      (fun _ _ => hg _) hb)).trans (single_le_sum (f:=fun a => ∑ b ∈ s, g (π * swap j a * swap i b)) (fun _ _ => sum_nonneg fun _ _ => hg _) ha)
  have hh := avg_le (f:=fun _ => c) hπ
  rw [avg_const,avg_sum] at hh
  have he (a b : I) : avg (fun π : Perm I => g (π * swap j a * swap i b)) = avg g := by
    simp_rw [mul_assoc]
    exact avg_perm _ _
  simpa only [avg_sum,he,sum_const,nsmul_eq_mul] using hh
end Best
