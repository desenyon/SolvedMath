module
public import Spine.Shuffle

@[expose] public section
namespace Spine
open Finset Real
variable {k q d r n : ℕ} {b : Bool}

noncomputable def pulse (u v : Fin q) : ℝ := if u = v then 1 else 0
noncomputable def active (P : Fin r → Fin q) (a : Fin q) := ∑ j, pulse a (P j)

theorem one_page (hr : 1 < r) {P : Fin r → Fin q} (hi : Function.Injective P)
    (a : Fin q) :
    exp (-(active P a)/((r:ℝ)-1)) ≤ avg (fun j => 1 - pulse a (P j)) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have e : avg (fun j => 1 - pulse a (P j)) = (r - active P a)/(r:ℝ) := by
    simp [avg,sum_sub_distrib,active]
  rw [e]
  by_cases he : ∃ i, a = P i
  · obtain ⟨i,rfl⟩ := he
    have ha : active P (P i) = 1 := by simp [active,pulse,hi.eq_iff]
    rw [ha,neg_div,exp_neg,inv_eq_one_div]
    have h₁ : 0 < (r:ℝ)-1 := by linarith
    rw [div_le_div_iff₀ (exp_pos _) (by linarith : (0:ℝ)<r)]
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (1/((r:ℝ)-1))) h₁.le
    rw [mul_add,mul_div_cancel₀ _ h₁.ne'] at h₂
    linarith
  have ha : active P a = 0 := by simp [active,pulse,not_exists.mp he]
  simp [ha,div_self (by linarith : (r:ℝ) ≠ 0)]

noncomputable def noneRight (P : Fin r → Fin q) (f : Fin n → Fin q) (v : Fin n → Fin r) :=
  ∏ j, (1 - pulse (f j) (P (v j)))

theorem all_pages (hr : 1 < r) {P : Fin r → Fin q} (hi : Function.Injective P)
    (f : Fin n → Fin q) :
    exp ((-(∑ j, active P (f j)))/((r:ℝ)-1)) ≤ avg (noneRight P f) := by
  have he : (-(∑ j, active P (f j)))/((r:ℝ)-1) =
      ∑ j, -active P (f j)/((r:ℝ)-1) := by
    simp only [div_eq_mul_inv,← sum_mul,sum_neg_distrib]
  rw [he,exp_sum]
  apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun j _ => one_page hr hi (f j)))
  unfold avg noneRight
  rw [prod_div_distrib,Fintype.prod_sum (fun j l => 1 - pulse (f j) (P l))]
  simp

theorem small_avg (hq : q = palette b k d) (hd : 0 < d) (hr : r ≤ d)
    (p : Fin n → (Fin k → Fin q) → Fin q) :
    avg (fun a => ∑ j, active (sampleAt hq hr a) (p j (spineAt hq hd a))) ≤
      (n:ℝ)*r/d := by
  unfold active
  rw [avg_sum]
  have hh : ∀ j, avg (fun a => ∑ l, pulse (p j (spineAt hq hd a)) (sampleAt hq hr a l)) ≤
      ∑ _ : Fin r, 1/(d:ℝ) := by
    intro j
    rw [avg_sum]
    exact sum_le_sum fun l _ => page_bound hq hd hr (p j) l
  apply (sum_le_sum (s:=univ) (fun j _ => hh j)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem lower_avg (hq : q = palette b k d) (hd : 0 < d) (hr : r ≤ d) (hr' : 1 < r)
    (p : Fin n → (Fin k → Fin q) → Fin q) :
    exp (-((n:ℝ)*r/d)/((r:ℝ)-1)) ≤
      avg (fun a => avg (noneRight (sampleAt hq hr a) (fun j => p j (spineAt hq hd a)))) := by
  let F := fun a => ∑ j, active (sampleAt hq hr a) (p j (spineAt hq hd a))
  have he : -(avg F)/((r:ℝ)-1) = avg (fun a => -F a/((r:ℝ)-1)) := by
    unfold avg; simp only [div_eq_mul_inv,← sum_mul,sum_neg_distrib]; ring
  have hb : (0:ℝ) ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hr'.le)
  apply le_trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (small_avg hq hd hr p)) hb))
  change exp (-(avg F)/_) ≤ _
  rw [he]
  apply (avg_exp _).trans
  exact avg_le fun a => all_pages hr' (sample_inj hq hr a) _
