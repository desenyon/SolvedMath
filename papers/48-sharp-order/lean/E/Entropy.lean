module
public import E.Relation
public import E.Induct

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

def few (a : V F n) (δ : ℝ) := weight a < δ

def lightSet (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  univ.filter (fun a : V F n => few a δ)

def baseS : ℝ := 101/100

theorem light_card {M : ℕ} (hM : 0<M) (b : size F ≤ (baseS-1)*baseS^M) [NeZero n] :
    (#(lightSet F n (1/(M:ℝ))) : ℝ) ≤ (baseS^2)^n := by
  let s := baseS
  have hs : 1<s := by unfold s baseS; norm_num
  have p : 0<s := by linarith
  let w := fun x : F => if x=0 then (1:ℝ) else 1/s^M
  have c : ∑ x, w x ≤ s := by
    have e : ∑ x, w x ≤ ∑ x : F, ((if x=0 then (1:ℝ) else 0) + 1/s^M) := by
      apply sum_le_sum
      intro x _
      by_cases g : x=0 <;> simp [g,w]; positivity
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at e
    apply e.trans
    rw [← mul_div_assoc,mul_one,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    exact b
  have u (a : V F n) (g : a ∈ lightSet F n (1/(M:ℝ))) :
      1/s^n ≤ ∏ i, w (a i) := by
    let l := univ.filter fun i => a i ≠ 0
    have r := (mem_filter.mp g).2
    unfold few weight at r
    have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [av_count,size,Fintype.card_fin,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at r
    have t : M * #l ≤ n := by
      rw [Nat.mul_comm]
      exact_mod_cast r.le
    rw [show (∏ i, w (a i)) = ∏ _i ∈ l, (1/s^M) by
      simp only [l,prod_filter,w,ite_not]]
    rw [prod_const,div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs.le t)
  have a : ∑ _a ∈ lightSet F n (1/(M:ℝ)), 1/s^n ≤ ∑ a : V F n, ∏ i, w (a i) := by
    apply (sum_le_sum u).trans
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    apply prod_nonneg
    intro y _
    unfold w
    split <;> positivity
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at a
  have e : (∑ a : V F n, ∏ i, w (a i)) = (∑ x, w x)^n := by
    rw [← show (∏ _i : Fin n, ∑ x, w x) = (∑ x, w x)^n by simp]
    exact (Fintype.prod_sum (fun _i : Fin n => w)).symm
  rw [e] at a
  apply a.trans
  rw [sq,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun x _ => by
    unfold w; split <;> positivity) c _) (by positivity)

def SmallWeight (F : Type) [Field F] [Fintype F] (δ : ℝ) :=
  0<δ ∧ δ<1/6 ∧ ∀ n : ℕ, 0<n → (#(lightSet F n δ) : ℝ) ≤ (baseS^2)^n

theorem some_weight (F : Type) [Field F] [Fintype F] :
    ∃ δ : ℝ, SmallWeight F δ := by
  have p : 1<baseS := by unfold baseS; norm_num
  obtain ⟨M,r,g⟩ := ((eventually_ge_atTop (7:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt p).eventually
      (eventually_ge_atTop (size F/(baseS-1))))).exists
  have u : (6:ℝ)<M := by exact_mod_cast r
  have h := (div_le_iff₀' (sub_pos.mpr p)).mp g
  refine ⟨1/M,by positivity,one_div_lt_one_div_of_lt (by norm_num) u,?_⟩
  intro n hn
  have : NeZero n := ⟨by omega⟩
  exact light_card (by omega) h
