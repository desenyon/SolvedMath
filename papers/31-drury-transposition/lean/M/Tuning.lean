module
public import M.Example

@[expose] public section
noncomputable section
namespace Remainder
open Real Transposition

def threshold : ℝ := 1000000000000000
def loss : ℝ := 4 + log 32 + tax

theorem cutoff_ok {t : ℝ} (hh : threshold ≤ t) :
    ∃ j : ℕ, 2 ≤ j ∧ 16*(1000000000+t) ≤ j ∧ (j:ℝ) ≤ 32*t ∧
      1000000*((j:ℝ)^2)^2 ≤ exp t := by
  unfold threshold at hh
  have hp : 0 < t := by linarith
  let j := ⌊32*t⌋₊
  have hu : (j:ℝ) ≤ 32*t := Nat.floor_le (by positivity)
  have hd : 32*t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (2:ℝ) ≤ j := by linarith
  refine ⟨j,by exact_mod_cast hj,by linarith,hu,?_⟩
  have e := pow_div_factorial_le_exp t hp.le 5
  norm_num [Nat.factorial] at e
  apply le_trans (b:=1000000*((32*t)^2)^2)
  · gcongr
  · linarith only [e,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t^4),
      show 0 ≤ t^4 by positivity]

theorem parameters {n : ℕ} (hn : 1000000 ≤ n) (h : threshold ≤ log (log (n+1:ℝ))) :
    ∃ j : ℕ, 2 ≤ j ∧ 16*(1000000000+log (log (n+1:ℝ))) ≤ j ∧
      log j ≤ log 32 + log (log (log (n+1:ℝ))) ∧ j^2 ≤ width n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp := log_pos (show (1:ℝ) < n+1 by linarith)
  have t : 0 < log (log (n+1:ℝ)) := lt_of_lt_of_le (by norm_num [threshold]) h
  obtain ⟨j,a,b,c,d⟩ := cutoff_ok h
  have e := log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
  rw [exp_log hp] at d
  have dj : 1000000*(j^2)^2 ≤ n := by
    exact_mod_cast (show 1000000*((j:ℝ)^2)^2 ≤ n by linarith)
  refine ⟨j,a,b,?_,?_⟩
  · rw [←log_mul (by norm_num) t.ne']
    apply log_le_log _ c; positivity
  · have hi := (width_ok hn).hi
    by_contra! ne
    have := Nat.pow_le_pow_left (show width n+1 ≤ j^2 by omega) 2
    omega

theorem ratio_cost {L C x e : ℝ} (hL : 1 ≤ L) (he : 0 ≤ e) (hc : e*L ≤ 1)
    (hC : C ≤ L) (hx : C+3 ≤ x*(1+e)^2) : C ≤ x := by
  have hp : 0 < (1+e)^2 := by positivity
  apply le_of_mul_le_mul_right _ hp
  have e1 : e ≤ 1 := by nlinarith
  have c := mul_le_mul_of_nonneg_left hC he
  have d := mul_le_mul_of_nonneg_left (c.trans hc) he
  linarith only [c,hc,d,hx,e1]

variable [Start] {n : ℕ}

theorem cost_ok (hn : 1000000 ≤ n)
    (hf : 16*(1000000000+log (log (n+1:ℝ))) ≤ first) :
    discount * reserve * log (n+1:ℝ) ≤ 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp := log_pos (show (1:ℝ) < n+1 by linarith)
  rw [discount,reserve,←exp_add,←exp_log hp,←exp_add,exp_le_one_iff]
  linarith

omit [Start] in
theorem lower {n : ℕ} (hn : 1000000 ≤ n) (hh : threshold ≤ log (log (n+1:ℝ))) :
    ∃ x ∈ realScores (n+1), center (n+1) - loss ≤ x := by
  obtain ⟨j,a,b,c,d⟩ := parameters hn hh
  let : Start := ⟨j,a⟩
  obtain ⟨x,hx,hy⟩ := witness (width_ok hn) d
  have p : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have u : (1:ℝ) ≤ log (log (n+1:ℝ)) := le_trans (by norm_num [threshold]) hh
  have hL : 1 ≤ log (n+1:ℝ) := by
    linarith [log_le_sub_one_of_pos (log_pos (show (1:ℝ) < n+1 by linarith))]
  refine ⟨x,hx,ratio_cost hL (by unfold discount reserve; positivity) (cost_ok hn b) ?_ ?_⟩
  · unfold center loss tax
    push_cast
    linarith [log_nonneg u,log_nonneg (by norm_num : (1:ℝ) ≤ 32),
      log_nonneg (by norm_num : (1:ℝ) ≤ 16000000)]
  · have v : log (n+1:ℝ) ≤ log n + 1 := by
      have e := log_le_sub_one_of_pos (div_pos (show 0 < (n:ℝ)+1 by positivity)
        (show (0:ℝ) < n by linarith))
      rw [log_div (by positivity) (by positivity)] at e
      have r : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    unfold center loss
    push_cast
    change log (n:ℝ) - log j - tax ≤ _ at hy
    linarith only [hy,c,v]

end Remainder
