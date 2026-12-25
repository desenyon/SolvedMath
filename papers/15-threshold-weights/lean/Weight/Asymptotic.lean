module

public import Weight.Upper
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section
noncomputable section
namespace Weight
open Finset Filter Topology Asymptotics

def count (d n : ℕ) := Fintype.card (Idx (Fin n) d)

theorem count_pos (d n : ℕ) : 0 < count d n := Fintype.card_pos

theorem count_step (d n : ℕ) : count (d+1) n = count d n + n.choose (d+1) := by
  let a := mons (Fin n) d
  let b := (univ : Finset (Fin n)).powersetCard (d+1)
  have he : mons (Fin n) (d+1) = a ∪ b := by
    ext s
    simp [a,b,mem_powersetCard]
    omega
  have hd : Disjoint a b := by
    rw [disjoint_left]
    intro s hs ht
    have h1 := (mem_mons _).mp hs
    have h2 := (mem_powersetCard.mp ht).2
    omega
  simp only [count,Idx,Fintype.card_coe,he,card_union_of_disjoint hd]
  simp [a,b]

theorem lim_choose (d : ℕ) : Tendsto (fun n : ℕ => (n.choose d : ℝ) / (n:ℝ)^d)
    atTop (𝓝 (1/(d.factorial:ℝ))) := by
  have h := (isEquivalent_iff_tendsto_one (v:=fun n : ℕ => (n:ℝ)^d/d.factorial)
    (l:=atTop) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      dsimp
      have := Nat.factorial_pos d
      positivity)).mp (isEquivalent_choose d)
  apply (h.div_const (d.factorial:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply]
  have := Nat.factorial_pos d
  field_simp

theorem lim_count (d : ℕ) : Tendsto (fun n : ℕ => (count d n : ℝ) / (n:ℝ)^d)
    atTop (𝓝 (1/(d.factorial:ℝ))) := by
  induction d with
  | zero =>
    have he (n : ℕ) : mons (Fin n) 0 = {∅} := by ext s; simp
    simp [count,Idx,he]
  | succ d ih =>
    have h := (ih.div_atTop tendsto_natCast_atTop_atTop).add (lim_choose (d+1))
    rw [zero_add] at h
    apply h.congr
    intro n
    rw [count_step,Nat.cast_add,add_div,pow_succ]
    ring

def scale (d n : ℕ) : ℝ := (n:ℝ)^d * Real.log n

def lead (d : ℕ) : ℝ := (d:ℝ) / (2 * d.factorial)

theorem scale_pos (d : ℕ) {n : ℕ} (hn : 1 < n) : 0 < scale d n :=
  mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hn))

theorem lead_pos {d : ℕ} (hd : 0 < d) : 0 < lead d := by
  have := Nat.factorial_pos d
  unfold lead
  positivity

theorem log_count (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (count d n) / Real.log n) atTop (𝓝 (d:ℝ)) := by
  have := Nat.factorial_pos d
  have h := ((lim_count d).log (by positivity)).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := h.add_const (d:ℝ)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hh := count_pos d n
  have hp := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  simp only [Function.comp_apply, Real.log_div (by positivity : (count d n:ℝ) ≠ 0)
    (by positivity : (n:ℝ)^d ≠ 0), Real.log_pow]
  field_simp
  ring

theorem log_det_bound (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (detBound (count d n)) / scale d n) atTop (𝓝 (lead d)) := by
  have h := ((lim_count d).mul (log_count d)).div_const 2
  rw [show (1/(d.factorial:ℝ) * d)/2 = lead d by unfold lead;ring] at h
  apply h.congr
  intro n
  have := count_pos d n
  simp only [detBound,Real.log_sqrt (by positivity : 0 ≤ (count d n:ℝ)^count d n),
    Real.log_pow,scale]
  ring

theorem log_loss {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (count d n) / scale d n) atTop (𝓝 0) := by
  have h := (log_count d).div_atTop ((tendsto_pow_atTop hd.ne').comp tendsto_natCast_atTop_atTop)
  apply h.congr
  intro n
  simp only [Function.comp_apply]
  unfold scale
  ring

end Weight
