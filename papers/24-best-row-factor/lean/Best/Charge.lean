module
public import Best.Strict

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ} {a x : Fin k → ℝ} (D : Table a x n)

def bill (D : Table a x n) (σ : Order n) (i : Fin n) :=
  (↑(k+k+2) : ℝ) * ((↑(k+k+2) : ℝ) * avg (fun π => gap D π σ i))

variable {σ : Order n} {i b : Fin n} {c δ : ℝ}

theorem bill_nn (hσ : σ ∈ live D) (i : Fin n) : 0 ≤ bill D σ i := by
  have ha := avg_le (f:=fun _ => 0) (fun π => gap_nn D π hσ i)
  rw [avg_const] at ha
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) ha)

theorem bill_lower (hσ : σ ∈ live D) (hne : i ≠ b)
    (h : ∀ π, lastTwo (window D σ i b) i b π → δ ≤ gap D π σ i) :
    δ ≤ bill D σ i := by
  have hv := last_cost (s:=window D σ i b) (mem_insert_self i _)
    (mem_insert_of_mem (mem_insert_self b _)) hne (fun π => gap D π σ i)
    (fun π => gap_nn D π hσ i) h
  have hn := avg_le (f:=fun _ => 0) (fun π => gap_nn D π hσ i)
  rw [avg_const] at hn
  have hc : (↑(window D σ i b).card : ℝ) ≤ ↑(k+k+2) := by
    exact_mod_cast window_card D σ i b
  apply hv.trans
  unfold bill
  exact mul_le_mul hc (mul_le_mul_of_nonneg_right hc hn) (mul_nonneg (by positivity) hn)
    (by positivity)

theorem bill_if_single (hσ : σ ∈ live D) (hd : floorCost a x δ)
    (hi : i ∈ D.M) (hne : i ≠ b) {t s : Fin k}
    (ht : D.slot i t = σ i) (hs : D.slot i s = σ b)
    (stop : b ∉ D.M ∨ D.A b (σ i) = 0) :
    δ ≤ bill D σ i := by
  apply bill_lower D hσ hne
  intro π h
  unfold gap
  rw [act_only D hσ hi h stop,ref_pair D hi h,←ht,←hs,D.val _ hi,D.val _ hi]
  exact charge_single hd t s

theorem bill_if_double (hσ : σ ∈ live D) (hd : floorCost a x δ)
    (hi : i ∈ D.M) (hb : b ∈ D.M) (hne : i ≠ b) {t s u v : Fin k}
    (ht : D.slot i t = σ i) (hs : D.slot i s = σ b)
    (hu : D.slot b u = σ b) (hv : D.slot b v = σ i)
    (hneq : splitProb (a t*a u) (a s*a v) ≠ splitProb (exp (x t)) (exp (x s))) :
    δ ≤ bill D σ i := by
  have h1 : D.A i (σ b) = a s := hs ▸ D.ent i hi s
  have h2 : D.A b (σ i) = a v := hv ▸ D.ent b hb v
  have h3 : D.A i (σ i) = a t := ht ▸ D.ent i hi t
  have h4 : D.A b (σ b) = a u := hu ▸ D.ent b hb u
  apply bill_lower D hσ hne
  intro π h
  unfold gap
  rw [act_both D hσ hi hb h (h1.symm ▸ D.pos s) (h2.symm ▸ D.pos v),
    ref_pair D hi h,h1,h2,h3,h4,←ht,←hs,D.val _ hi,D.val _ hi]
  exact charge_double hd D.pos t s u v hneq

theorem pay (hσ : σ ∈ live D) (hk : 3 ≤ k) (hb : balanced a x c)
    (hd : floorCost a x δ) (hv : varied a) (hi : i ∈ D.M) :
    ∃ b, i ∈ support D σ b ∧ δ ≤ bill D σ b := by
  have hl := (live_iff D σ).mp hσ
  obtain ⟨t,ht⟩ := D.cover i hi _ (hl i)
  have hs : ∃ s, a t ≠ a s := by
    obtain ⟨u,v,h⟩ := hv
    by_contra! hn; exact h ((hn u).symm.trans (hn v))
  obtain ⟨s,hs⟩ := hs
  let b := owner D σ i s
  have hsb : D.slot i s = σ b := by simp [b,owner]
  have hne : i ≠ b := by
    intro e
    exact hs (congrArg a (D.inj i hi (ht.trans ((congrArg σ e).trans hsb.symm))))
  have hii : i ∈ support D σ i := by simpa using support_mem D σ hi _ (hl i)
  by_cases stop : b ∉ D.M ∨ D.A b (σ i) = 0
  · exact ⟨i,hii,bill_if_single D hσ hd hi hne ht hsb stop⟩
  push Not at stop
  have hp := lt_of_le_of_ne (D.nn b (σ i)) (Ne.symm stop.2)
  obtain ⟨u,hu⟩ := D.cover b stop.1 _ (hl b)
  obtain ⟨v,hvv⟩ := D.cover b stop.1 _ hp
  rcases not_both D.pos hb hk hs u v with h|h
  · exact ⟨i,hii,bill_if_double D hσ hd hi stop.1 hne ht hsb hu hvv h⟩
  · refine ⟨b,by simpa using support_mem D σ stop.1 _ hp,?_⟩
    apply bill_if_double D hσ hd stop.1 hi hne.symm hu hvv ht hsb
    rw [mul_comm (a u),mul_comm (a v)]
    exact h

theorem pay_sum (hσ : σ ∈ live D) (hk : 3 ≤ k) (hb : balanced a x c)
    (hd : floorCost a x δ) (hv : varied a) :
    D.M.card * δ ≤ (k:ℝ) * ∑ b, bill D σ b := by
  classical
  let f := fun (b i : Fin n) => if i ∈ support D σ b then bill D σ b else 0
  have hnn (b i : Fin n) : 0 ≤ f b i := by
    unfold f; split
    · exact bill_nn D hσ b
    · exact le_rfl
  calc
    _ = ∑ _i ∈ D.M, δ := by simp
    _ ≤ ∑ i ∈ D.M, ∑ b, f b i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨b,hb',hp⟩ := pay D hσ hk hb hd hv hi
      have h : δ ≤ f b i := by simpa [f,hb'] using hp
      exact h.trans (single_le_sum (f:=fun b => f b i) (fun b _ => hnn b i) (mem_univ b))
    _ ≤ ∑ i, ∑ b, f b i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => sum_nonneg fun b _ => hnn b i
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro b _
      simp only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_card D σ b) (bill_nn D hσ b)

def rebate (k : ℕ) (δ : ℝ) := δ / ((k:ℝ) * ((↑(k+k+2) : ℝ) * ↑(k+k+2)))

theorem rebate_pos (hk : 3 ≤ k) (hd : 0 < δ) : 0 < rebate k δ := by
  have hp : 0 < k := by omega
  unfold rebate; positivity

theorem marked_bound (hk : 3 ≤ k) (hb : balanced a x c)
    (hd : floorCost a x δ) (hv : varied a) (hn : (live D).Nonempty) :
    log (perm D.A) ≤ ∑ i, base D c i - D.M.card * rebate k δ := by
  apply universal D hb hn
  intro σ hσ
  have hh := pay_sum D hσ hk hb hd hv
  unfold rebate
  have hp : 0 < k := by omega
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold bill at hh
  simp only [← mul_sum] at hh
  exact hh.trans_eq (by ring)

end Best
