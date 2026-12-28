module
public import E.Alone

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n d : ℕ} {J : Type}

def topFactor (q : ℝ) := 4/5/q^2

theorem split_pairs (v : Fin (m+1) → J → F) (c : ℝ) (a : c ≤ chance v)
    (b : c ≤ 2/size F*(1/size F)*(1/size F)) (q : 3≤size F) :
    c ≤ topFactor (size F) * pairs v (·=0) + 144 * pairs v (· ≠ 0) := by
  have p := size_pos F
  have k : 0 ≤ topFactor (size F) := by unfold topFactor;positivity
  have g : 0 ≤ pairs v (·=0) := av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _
  have j : 0 ≤ pairs v (·≠0) := av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _
  by_cases l : 1/12 ≤ av (fun i => ind (v i ≠ 0))
  · apply le_add_of_nonneg_of_le (mul_nonneg k g)
    have h := pair_estimate v (·≠0) (mix v) (chance v) (1/12) (chance_eq v)
    linarith [mul_le_mul_of_nonneg_right l (chance_nonneg v)]
  have r : av (fun i => ind (v i = 0)) + av (fun i => ind (v i ≠ 0)) = 1 := by
    rw [← av_add,← av_const (X:=Fin (m+1)) 1]
    exact av_eq fun i => by by_cases e : v i=0 <;> simp [ind,e]
  have h : 5/6 ≤ pairs v (·=0) := by
    have t (i j : Fin (m+1)) : ind (v i=0)+ind (v j=0)-1 ≤
        ind (v i = v j ∧ v i=0) := by
      by_cases x : v i=0 <;> by_cases y : v j=0 <;> simp [ind,x,y]; split <;> norm_num
    have s := av_le fun i => av_le (t i)
    simp only [av_sub,av_add,av_const] at s
    unfold pairs
    linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply b.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h k)
  unfold topFactor
  field_simp
  linarith

theorem cost_le (odd : (2:F) ≠ 0) (δ : ℝ) (A : Arr F (n+1) (m+2)) :
    costTwo A ≤
      ind (Bad A ∧ column_sparse A δ) +
      ind (Bad A ∧ ¬multiple A ∧ ¬column_sparse A δ) +
      topFactor (size F) * (ind (Bad A)*pairs (prof A) (·=0)) +
      144 * (ind (Bad A)*pairs (prof A) (·≠0)) := by
  have p := size_pos F
  have r : 0 ≤ topFactor (size F) := by unfold topFactor;positivity
  have h : 0 ≤ pairs (prof A) (·=0) := av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _
  have j : 0 ≤ pairs (prof A) (·≠0) := av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _
  by_cases b : Bad A
  · simp only [b,true_and,yes trivial,one_mul]
    by_cases v : multiple A
    · apply le_trans _ (show
        topFactor (size F)*pairs (prof A) (·=0) + 144*pairs (prof A) (·≠0) ≤ _
        by linarith [ind_nonneg (column_sparse A δ),ind_nonneg (¬multiple A ∧ ¬column_sparse A δ)])
      apply split_pairs _ _ _ (two_multi odd _ v) (size_three odd)
      exact av_le fun x => av_bound fun y => ind_mono fun g => (two_bad g).2.1
    have a : costTwo A ≤ 1 := av_bound fun _ => av_bound fun _ => ind_le_one _
    by_cases c : column_sparse A δ
    · rw [yes c]
      exact a.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (ind_nonneg _)) (by positivity)) (by positivity))
    rw [yes (And.intro v c),no c,zero_add]
    exact a.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  simp only [b,false_and,no (id : ¬False),zero_mul,mul_zero,zero_add]
  exact av_bound fun x => av_bound fun y => (no (fun g => b (two_bad g).1)).le

theorem two_av (F : Type) [Field F] [Fintype F] (m n : ℕ) :
    beta F (n+2) m = av (fun A : Arr F n m => costTwo A) := by
  rw [beta,av_prepend,av_prepend]
  exact av_eq fun _ => av_swap _

theorem tail_step (odd : (2:F) ≠ 0) (e : m+d=n+1) (hd : 3≤d)
    {δ : ℝ} (s : SmallWeight F δ)
    (z : av (fun u => charge F (n+1) u δ) ≤ 2/size F^(n+1)) :
    beta F (n+3) (m+2) ≤
      ((m:ℝ)+2) * (2/size F^(n+1)) +
      (1/δ) * ((2/size F^(d-2))*beta F n (m+1)) +
      topFactor (size F) * beta F (n+1) m +
      (topFactor (size F) + 144) *
        (cap (size F) d * beta F (n+1) (m+1) + beta F (n+1) (m+2)/((m:ℝ)+2)) := by
  rw [two_av]
  apply (av_le (cost_le odd δ)).trans
  rw [av_add,av_add,av_add,av_mul,av_mul 144]
  have u := alone_cost F (m:=m+1) (n:=n) (d:=d-2) (by omega) s.1 (by linarith [s.2.1])
  have r := pair_bound odd e (fun v => v=0)
  have t := pair_bound odd e (fun v => v≠0)
  rw [yes rfl,one_mul] at r
  rw [no (not_not.mpr rfl),zero_mul,zero_add] at t
  have w : av (fun A : Arr F (n+1) (m+2) => ind (Bad A ∧ column_sparse A δ)) ≤
      ((m:ℝ)+2)*(2/size F^(n+1)) := by
    obtain ⟨l,rfl⟩ : ∃ l,n=l+1 := ⟨n-1,by omega⟩
    have y := charge_sparse (F:=F) (m:=m+1) (n:=l) δ (by omega)
    rw [Nat.cast_add,Nat.cast_one,show (m:ℝ)+1+1=m+2 by ring] at y
    exact y.trans (mul_le_mul_of_nonneg_left z (by positivity))
  have k : 0 ≤ topFactor (size F) := by have := size_pos F;unfold topFactor;positivity
  linarith only [w,u,mul_le_mul_of_nonneg_left r k,t]
