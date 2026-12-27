module
public import M.Tuning

@[expose] public section
noncomputable section
namespace Transposition
open Real Asymptotics Filter Remainder

theorem finite_bounds {n : ℕ} (hn : 1000001 ≤ n) (hl : threshold ≤ log (log n)) :
    center n - loss ≤ cReal n ∧ cReal n ≤ cComplex n ∧ cComplex n ≤ center n + offset := by
  have hm : 44 ≤ log (log n) := (show 44 ≤ threshold by norm_num [threshold]).trans hl
  have ub : ∀ x ∈ complexScores n, x ≤ center n + offset := fun _ => upper hm
  have b : BddAbove (complexScores n) := ⟨_,fun _ => upper hm⟩
  have e : ∃ x ∈ realScores n, center n - loss ≤ x := by
    cases n with
    | zero => omega
    | succ n => exact lower (by omega) (by simpa using hl)
  obtain ⟨x,hx,hy⟩ := e
  exact ⟨hy.trans (le_csSup (b.mono (real_sub n)) hx),
    csSup_le ⟨x,hx⟩ (fun _ ha => le_csSup b (real_sub n ha)),
    csSup_le ⟨x,real_sub n hx⟩ ub⟩

theorem logs : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem sandwich (f : ℕ → ℝ) (hf : f = cReal ∨ f = cComplex) :
    ∀ᶠ n in atTop, center n - loss ≤ f n ∧ f n ≤ center n + offset := by
  filter_upwards [eventually_ge_atTop 1000001,logs.eventually (eventually_ge_atTop threshold)]
    with n hn hl
  obtain ⟨a,b,c⟩ := finite_bounds hn hl
  rcases hf with rfl|rfl
  · exact ⟨a,b.trans c⟩
  · exact ⟨a.trans b,c⟩

theorem remainder (f : ℕ → ℝ) (hf : f = cReal ∨ f = cComplex) :
    (fun n : ℕ => f n - (log n - log (log (log n)))) =O[atTop] (fun _ => (1:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨max loss offset,?_⟩
  filter_upwards [sandwich f hf] with n h
  change ‖f n - center n‖ ≤ max loss offset * ‖(1:ℝ)‖
  rw [Real.norm_eq_abs,norm_one,mul_one,abs_le]
  constructor <;> linarith [le_max_left loss offset,le_max_right loss offset,h.1,h.2]

theorem real_second :
    (fun n : ℕ => cReal n - (log n - log (log (log n)))) =O[atTop] (fun _ => (1:ℝ)) :=
  remainder _ (Or.inl rfl)

theorem complex_second :
    (fun n : ℕ => cComplex n - (log n - log (log (log n)))) =O[atTop] (fun _ => (1:ℝ)) :=
  remainder _ (Or.inr rfl)

theorem unbounded_loss (f : ℕ → ℝ) (hf : f = cReal ∨ f = cComplex) :
    Tendsto (fun n : ℕ => log n - f n) atTop atTop := by
  have a : Tendsto (fun n : ℕ => log (log (log n))) atTop atTop :=
    tendsto_log_atTop.comp logs
  apply tendsto_atTop.2
  intro b
  filter_upwards [sandwich f hf,a.eventually (eventually_ge_atTop (b+offset))] with n h e
  have u := h.2
  unfold center at u
  linarith

end Transposition
