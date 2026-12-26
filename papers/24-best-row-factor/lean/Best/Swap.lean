module
public import Best.Base

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {I : Type} [Fintype I] [LinearOrder I]

theorem tail_swap {π : Perm I} {i j : I} (h : π i ≤ π j) :
    tail (π * swap i j) j = tail π i := by
  ext v
  simp only [in_tail,Perm.mul_apply,swap_apply_right]
  by_cases hi : v = i
  · simp [hi,h]
  by_cases hj : v = j
  · simp [hj,h]
  rw [swap_apply_of_ne_of_ne hi hj]

theorem tail_swap_late {π : Perm I} {i j : I} (h : π i < π j) :
    (tail (π * swap i j) i).erase i = (tail π j).erase j := by
  ext v
  simp only [mem_erase,in_tail,Perm.mul_apply,swap_apply_left]
  by_cases hi : v = i
  · simp [hi,h.not_ge]
  by_cases hj : v = j
  · simp [hj,h.not_ge]
  rw [swap_apply_of_ne_of_ne hi hj]
  simp [hi,hj]

def term (x : I → ℝ) (i : I) (π : Perm I) :=
  log (mass (fun t => exp (x t)) π i)

def paired (x : I → ℝ) (i j : I) (π : Perm I) :=
  (term x i π - term x j π) + (term x i (π * swap i j) - term x j (π * swap i j))

theorem paired_late (x : I → ℝ) {π : Perm I} {i j : I} (h : π i < π j) :
    paired x i j π = log ((∑ v ∈ (tail π j).erase j, exp (x v)) + exp (x i))
      - log ((∑ v ∈ (tail π j).erase j, exp (x v)) + exp (x j)) := by
  unfold paired term mass
  rw [tail_swap h.le, ← sum_erase_add (tail π j) (fun t => exp (x t)) (a:=j) (by simp),
    ← sum_erase_add (tail (π * swap i j) i) (fun t => exp (x t)) (a:=i) (by simp),
    tail_swap_late h]
  ring

theorem paired_form (x : I → ℝ) {π : Perm I} {i j : I} (hne : i ≠ j) :
    ∃ c : ℝ, 0 ≤ c ∧ ((∃ v, π i < π v ∧ π j < π v) → 0 < c) ∧
      paired x i j π = log (c + exp (x i)) - log (c + exp (x j)) := by
  rcases lt_or_gt_of_ne (π.injective.ne hne) with h|h
  · refine ⟨_,?_,?_,paired_late x h⟩
    · exact sum_nonneg fun _ _ => (exp_pos _).le
    · rintro ⟨v,_,hv⟩
      exact sum_pos (fun _ _ => exp_pos _) ⟨v,mem_erase.mpr
        ⟨fun he => hv.ne' (congrArg π he),(in_tail _ _ _).mpr hv.le⟩⟩
  · have h' : (π * swap i j) i < (π * swap i j) j := by simp [h]
    have hh := paired_late x h'
    have he : paired x i j π = paired x i j (π * swap i j) := by
      simp only [paired,mul_assoc,swap_mul_self,mul_one]; ring
    refine ⟨_,?_,?_,he.trans hh⟩
    · exact sum_nonneg fun _ _ => (exp_pos _).le
    · rintro ⟨v,hi,hj⟩
      have vi : v ≠ i := fun e => hi.ne' (congrArg π e)
      have vj : v ≠ j := fun e => hj.ne' (congrArg π e)
      exact sum_pos (fun _ _ => exp_pos _) ⟨v,mem_erase.mpr
        ⟨vj,(in_tail _ _ _).mpr (by simp [swap_apply_of_ne_of_ne vi vj,hi.le])⟩⟩

theorem paired_avg (x : I → ℝ) (i j : I) :
    avg (paired x i j) = 2 * (U x i - U x j) := by
  let f := fun π => term x i π - term x j π
  change avg (fun π => f π + f (π * swap i j)) = _
  rw [avg_add,avg_perm]
  unfold f
  rw [avg_sub]
  change U x i - U x j + (U x i - U x j) = _
  ring

theorem log_shift (a b c : ℝ) (h : b ≤ a) (hc : 0 ≤ c) :
    0 ≤ log (c+exp a) - log (c+exp b) ∧ log (c+exp a) - log (c+exp b) ≤ a-b ∧
    (b < a → 0 < c → log (c+exp a) - log (c+exp b) < a-b) := by
  have h₁ : 0 < c+exp a := by positivity
  have h₂ : 0 < c+exp b := by positivity
  refine ⟨sub_nonneg.mpr (log_le_log h₂ (by gcongr)),?_⟩
  rw [← log_div h₁.ne' h₂.ne',← log_exp (a-b),exp_sub,log_le_log_iff (by positivity)
    (by positivity), log_lt_log_iff (by positivity) (by positivity)]
  constructor
  · rw [div_le_div_iff₀ h₂ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hc]
  · intro ha hcc
    rw [div_lt_div_iff₀ h₂ (exp_pos _)]
    nlinarith [mul_lt_mul_of_pos_left (exp_lt_exp.mpr ha) hcc]

theorem U_pair (x : I → ℝ) {i j : I} (h : x j ≤ x i) :
    0 ≤ U x i - U x j ∧ 2 * (U x i - U x j) ≤ x i - x j ∧
    (x j < x i → 3 ≤ Fintype.card I → 2 * (U x i - U x j) < x i - x j) := by
  by_cases he : i = j
  · subst j; simp
  have hh (π : Perm I) : 0 ≤ paired x i j π ∧ paired x i j π ≤ x i - x j ∧
      (x j < x i → (∃ v, π i < π v ∧ π j < π v) → paired x i j π < x i - x j) := by
    obtain ⟨c,hc,hpos,eq⟩ := paired_form x (π:=π) he
    rw [eq]
    obtain ⟨ha,hb,hd⟩ := log_shift _ _ _ h hc
    exact ⟨ha,hb,fun e v => hd e (hpos v)⟩
  have hp := avg_le (f:=fun _ => 0) (g:=paired x i j) fun π => (hh π).1
  rw [avg_const,paired_avg] at hp
  refine ⟨by linarith,?_,?_⟩
  · have hu := avg_le (f:=paired x i j) (g:=fun _ => x i - x j) fun π => (hh π).2.1
    rwa [avg_const,paired_avg] at hu
  · intro hl hn
    have hq : ¬(univ : Finset I) ⊆ {i,j} := by
      intro sub
      have hc := card_le_card sub
      rw [card_univ,card_pair he] at hc
      omega
    obtain ⟨v,_,hv⟩ := not_subset.mp hq
    simp at hv
    obtain ⟨z,_,hz⟩ := exists_max_image univ id ⟨i,mem_univ _⟩
    let π := swap v z
    have htop (a : I) (ha : v ≠ a) : π a < π v := by
      apply lt_of_le_of_ne _ (π.injective.ne ha.symm)
      simpa [π] using hz (π a) (mem_univ _)
    have hs := avg_lt (f:=paired x i j) (g:=fun _ => x i-x j) (fun ρ => (hh ρ).2.1)
      ⟨π,(hh π).2.2 hl ⟨v,htop i hv.1,htop j hv.2⟩⟩
    rwa [avg_const,paired_avg] at hs

end Best
