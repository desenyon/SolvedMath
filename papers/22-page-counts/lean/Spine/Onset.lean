module
public import Spine.Scale
public import Mathlib.Order.Bounds.Defs

@[expose] public section
namespace Spine
open Real
variable {k d : ℕ} {b : Bool} {t : ℝ}

def pageCounts (b : Bool) (k d : ℕ) : Set ℕ :=
  {n | Can b (Fin (palette b k d)) k n}

theorem onset_bounds (b : Bool) (hk : 16 ≤ k) (hd : k ≤ d)
    (ht : 0 < t) (htu : t ≤ 1/12) (hl : 1 ≤ t^2*k) (hc : log (2*d) ≤ t^2*k/2) :
    ∃ n, IsLeast (pageCounts b k d) n ∧
      log ((d:ℝ)/k) - 5*t ≤ (n:ℝ)/d ∧
      (n:ℝ)/d ≤ log ((d:ℝ)/k) + 13*t := by
  classical
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (k:ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (0:ℝ) < d := by linarith
  have hk₁ : (0:ℝ) < k := by linarith
  have he : t^2 ≤ t := by nlinarith
  have hkt : 1 ≤ t*k := hl.trans (mul_le_mul_of_nonneg_right he hk₁.le)
  have hdt := hkt.trans (mul_le_mul_of_nonneg_left hd' ht.le)
  have hlog : log (d:ℝ) ≤ k/2 :=
    (log_le_log hd₁ (by linarith : (d:ℝ) ≤ 2*d)).trans
      (hc.trans (by nlinarith))
  let a := log ((d:ℝ)/k)
  have ha : 0 ≤ a := log_nonneg ((one_le_div hk₁).mpr hd')
  let m := ⌈d*(a+12*t)⌉₊
  have hm : (m:ℝ) ≤ d*(a+12*t)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hq : 0 < palette b k d := by unfold palette; omega
  let _ : NeZero (palette b k d) := ⟨hq.ne'⟩
  have hw : m ∈ pageCounts b k d := by
    have hq' : (palette b k d:ℝ) ≤ 2*d := by
      exact_mod_cast (show palette b k d ≤ 2*d by unfold palette; split <;> omega)
    apply finite_win (Fintype.card_fin _) (by omega : 0 < d) (by omega : 0 < k)
      ht (by linarith) hkt (small_miss (by omega) (by omega) ht htu (Nat.le_ceil _))
    · rw [Fintype.card_fin]
      exact (log_le_log (by positivity) hq').trans hc
    exact room hk hd hlog htu hkt hm
  have hex : ∃ n, n ∈ pageCounts b k d := ⟨m,hw⟩
  refine ⟨Nat.find hex,⟨Nat.find_spec hex,fun _ h => Nat.find_min' hex h⟩,
    threshold_lower hk hd ht htu hl (Nat.find_spec hex),?_⟩
  have hmin : (Nat.find hex:ℝ) ≤ m := by exact_mod_cast Nat.find_min' hex hw
  rw [div_le_iff₀ hd₁]
  unfold a at hm
  linarith

theorem uniform_onset {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k d : ℕ, K ≤ k → k ≤ d → log (2*d) ≤ c*k →
      ∀ b : Bool, ∃ n, IsLeast (pageCounts b k d) n ∧
        |(n:ℝ)/d - log ((d:ℝ)/k)| < ε := by
  let t := min (ε/14) (1/12)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have he : 13*t < ε := by linarith [show t ≤ ε/14 from min_le_left ..]
  refine ⟨t^2/2,by positivity,max 16 ⌈1/t^2⌉₊,?_⟩
  intro k d hk hd hc b
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  have hl := (div_le_iff₀ (by positivity : (0:ℝ)<t^2)).mp (Nat.ceil_le.mp hk')
  obtain ⟨n,hn,h₁,h₂⟩ := onset_bounds b hk hd ht (min_le_right ..) (by linarith) (by linarith)
  exact ⟨n,hn,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
