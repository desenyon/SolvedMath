module
public import Best.Balance

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {I : Type} [Fintype I] [LinearOrder I]

def objective (a q : I → ℝ) : ℝ :=
  ∑ j, q j * (log (a j) + avg (fun π : Perm I => log (mass q π j)) - log (q j))

def prob (q : I → ℝ) := (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

def R (a : I → ℝ) : ℝ := exp (sSup {v | ∃ q, prob q ∧ objective a q = v})

def balanced (a x : I → ℝ) (c : ℝ) := ∀ j, log (a j) + U x j - x j = c

theorem swap_mass (p q : I → ℝ) (i j : I) :
    avg (fun π : Perm I => if π i ≤ π j then p i * q j / mass p π i else 0) =
    avg (fun π : Perm I => if π j ≤ π i then p i * q j / mass p π j else 0) := by
  rw [← avg_perm (swap i j) (fun π => if π j ≤ π i then p i * q j / mass p π j else 0)]
  congr 1; funext π
  simp only [Perm.mul_apply,swap_apply_left,swap_apply_right]
  split
  · next h => unfold mass; rw [tail_swap h]
  · rfl

theorem mass_sum (p q : I → ℝ) (hp : ∀ j, 0 < p j) :
    ∑ i, avg (fun π => p i * mass q π i / mass p π i) = ∑ j, q j := by
  calc
    _ = ∑ i, ∑ j, avg (fun π : Perm I =>
        if π i ≤ π j then p i * q j / mass p π i else 0) := by
      apply sum_congr rfl
      intro i _
      rw [← avg_sum univ (fun π j => if π i ≤ π j then p i * q j / mass p π i else 0)]
      congr 1; funext π
      rw [← sum_filter]
      simp [mass,tail,mul_sum,div_eq_mul_inv,sum_mul]
    _ = ∑ j, ∑ i, avg (fun π : Perm I =>
        if π j ≤ π i then p i * q j / mass p π j else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => swap_mass p q i j
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← avg_sum univ (fun π i => if π j ≤ π i then p i * q j / mass p π j else 0)]
      refine Eq.trans ?_ (avg_const (I:=Perm I) (q j))
      congr 1; funext π
      rw [←sum_filter]
      have h := (mass_pos hp π j).ne'
      simp only [div_eq_mul_inv,←sum_mul]
      change mass p π j * q j * (mass p π j)⁻¹ = _
      field_simp

theorem one_term (w x t : ℝ) (h : 0 ≤ w) (ht : 0 ≤ t) (hw : 0 < w → 0 < t) :
    w * (log t - log w) ≤ w * (-x) + exp x * t - w := by
  rcases h.eq_or_lt with h|h
  · rw [← h]; simp [mul_nonneg (exp_pos x).le ht]
  have h' := hw h
  have hb := log_le_sub_one_of_pos (show 0 < exp x * t / w by positivity)
  rw [log_div (by positivity) h.ne',log_mul (exp_pos x).ne' h'.ne',log_exp] at hb
  have hc := mul_le_mul_of_nonneg_left hb h.le
  rw [mul_sub w (_ / w),mul_div_cancel₀ _ h.ne'] at hc
  linarith

theorem objective_le {a x : I → ℝ} {c : ℝ} (h : balanced a x c)
    {q : I → ℝ} (hq : prob q) : objective a q ≤ c := by
  let p := fun i => exp (x i)
  have hp : ∀ i, 0 < p i := fun _ => exp_pos _
  have hb (j : I) (π : Perm I) :
      q j * (log (a j) + log (mass q π j) - log (q j)) ≤
      q j * (log (a j) + log (mass p π j) - x j) +
        p j * mass q π j / mass p π j - q j := by
    have hn := self_le_mass hq.1 π j
    have hm := mass_pos hp π j
    have hh := one_term (q j) (x j) (mass q π j / mass p π j) (hq.1 j)
      (div_nonneg ((hq.1 j).trans hn) hm.le) (fun hqj => div_pos (hqj.trans_le hn) hm)
    rcases (hq.1 j).eq_or_lt with hj|hj
    · rw [←hj]; simp only [zero_mul,zero_add,sub_zero]
      exact div_nonneg (mul_nonneg (hp _).le ((hq.1 j).trans hn)) hm.le
    rw [log_div (hj.trans_le hn).ne' hm.ne',← mul_div_assoc] at hh
    change _ ≤ _ + exp (x j) * _ / _ - _
    linarith
  have hi (j : I) :
      q j * (log (a j) + avg (fun π => log (mass q π j)) - log (q j)) ≤
        q j * c + avg (fun π => p j * mass q π j / mass p π j) - q j := by
    have hh := avg_le (hb j)
    simp only [avg_mul,avg_sub,avg_add,avg_const] at hh
    rw [←h j]
    exact hh
  apply (sum_le_sum (s:=univ) fun j _ => hi j).trans
  rw [sum_sub_distrib,sum_add_distrib,mass_sum p q hp,← sum_mul,hq.2]
  linarith

theorem balanced_R [Nonempty I] {a x : I → ℝ} {c : ℝ} (h : balanced a x c) :
    R a = exp c := by
  let s := ∑ i, exp (x i)
  have hs : 0 < s := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  let q := fun i => exp (x i) / s
  have hq : prob q := by
    refine ⟨fun i => div_nonneg (exp_pos _).le hs.le,?_⟩
    simp only [q,div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  have he (i : I) : log (a i) + avg (fun π => log (mass q π i)) - log (q i) = c := by
    have hw : q = fun j => exp (x j + -log s) := by
      funext j; simp [exp_add,exp_neg,exp_log hs,q,div_eq_mul_inv]
    rw [hw,log_exp]
    change log (a i) + U (fun j => x j + -log s) i - _ = c
    rw [U_shift]
    linarith [h i]
  have ho : objective a q = c := by
    unfold objective
    simp_rw [he]
    rw [←sum_mul,hq.2,one_mul]
  unfold R
  congr 1
  apply IsGreatest.csSup_eq
  exact ⟨⟨q,hq,ho⟩, by rintro _ ⟨p,hp,rfl⟩; exact objective_le h hp⟩

end Best
