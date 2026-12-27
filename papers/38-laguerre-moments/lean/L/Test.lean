module
public import L.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace Lag
open Finset Filter Topology

def atom (t : ℝ) : ℕ → ℝ := fun k => t^k

def Admissible (f : ℕ → ℝ) :=
  ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ t : ℝ, 0 ≤ t → 0 ≤ ∑ k ∈ s, a k * t^k) →
    0 ≤ ∑ k ∈ s, a k * f k

theorem atom_good (t : ℝ) (ht : 0 ≤ t) : Admissible (atom t) := fun _ _ h => h t ht

theorem Admissible.scale {f : ℕ → ℝ} (h : Admissible f) (x : ℝ) (hx : 0 ≤ x) :
    Admissible (fun k => x^k * f k) := by
  intro s a ha
  simp only [← mul_assoc]
  exact h s (fun k => a k * x^k) fun t ht => by simpa only [mul_pow,← mul_assoc] using ha (x*t) (mul_nonneg hx ht)

theorem Admissible.scalar {f : ℕ → ℝ} (h : Admissible f) (x : ℝ) (hx : 0 ≤ x) :
    Admissible (fun k => x * f k) := by
  intro s a ha
  simpa only [Finset.mul_sum,mul_left_comm x] using mul_nonneg hx (h s a ha)

theorem admissible_limit {ι : Type} {l : Filter ι} [NeBot l] {f : ℕ → ℝ} {g : ι → ℕ → ℝ}
    (h : ∀ᶠ i in l, Admissible (g i)) (e : ∀ k, Tendsto (fun i => g i k) l (𝓝 (f k))) :
    Admissible f := by
  intro s a ha
  exact ge_of_tendsto (tendsto_finsetSum _ (fun k _ => (e k).const_mul (a k)))
    (h.mono fun i hi => hi s a ha)

theorem linear_finite (L : (ℕ → ℝ) →L[ℝ] ℝ) :
    ∃ s : Finset ℕ, ∃ a : ℕ → ℝ, ∀ g : ℕ → ℝ, L g = ∑ k ∈ s, a k * g k := by
  have hp : L ⁻¹' (Set.Iio 1) ∈ 𝓝 (0 : ℕ → ℝ) :=
    L.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
  rw [nhds_pi,Filter.mem_pi'] at hp
  obtain ⟨s,t,ht,hsub⟩ := hp
  have vanish (g : ℕ → ℝ) (hg : ∀ k ∈ s, g k = 0) : L g = 0 := by
    by_contra ne
    have e : (L g)⁻¹ • g ∈ (s : Set ℕ).pi t := by
      intro i hi
      simpa only [Pi.smul_apply,hg i hi,smul_zero,Pi.zero_apply] using mem_of_mem_nhds (ht i)
    have h : L ((L g)⁻¹ • g) < 1 := hsub e
    simp [ne] at h
  let v (i j : ℕ) : ℝ := if i=j then 1 else 0
  refine ⟨s,fun k => L (v k),fun g => ?_⟩
  have h := vanish (g - ∑ i ∈ s, g i • v i) (by
    intro k hk
    simp [Finset.sum_apply,v,hk])
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at h
  rw [h]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem Admissible.eval {f : ℕ → ℝ} (h : Admissible f) (L : (ℕ → ℝ) →L[ℝ] ℝ)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ L (atom t)) : 0 ≤ L f := by
  obtain ⟨s,a,he⟩ := linear_finite L
  rw [he]
  exact h s a fun t ht => by simpa only [he,atom] using hp t ht

theorem polynomial_growth (L : (ℕ → ℝ) →L[ℝ] ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, R ≤ t →
      -L (atom t) ≤ A * (t/R)^n := by
  obtain ⟨s,a,he⟩ := linear_finite L
  refine ⟨∑ k ∈ s, |a k| * R^k,sum_nonneg (fun _ _ => by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (s.sup id)] with n hn t ht
  rw [he,←Finset.sum_neg_distrib,sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := le_trans (Finset.le_sup (f:=id) hk) hn
  have hr : 1 ≤ t/R := (one_le_div hR).mpr ht
  have ht' := hR.trans_le ht
  calc
    _ ≤ |a k| * t^k := by
      rw [←neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg ht'.le k)
    _ = |a k| * R^k * (t/R)^k := by rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ hR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hk') (by positivity)

theorem Admissible.restrict {f : ℕ → ℝ} (h : Admissible f) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hg : ∀ k, f k ≤ r^k)
    (L : (ℕ → ℝ) →L[ℝ] ℝ) (hp : ∀ t ∈ Set.Icc 0 R, 0 ≤ L (atom t)) :
    0 ≤ L f := by
  have hpos := hr.trans hR
  obtain ⟨A,hA,hbig⟩ := polynomial_growth L hpos
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r/R by positivity)
    ((div_lt_one hpos).mpr hR)
  have he : Tendsto (fun n : ℕ => L f + A * (r/R)^n) atTop (𝓝 (L f)) := by
    simpa using (hn.const_mul A).const_add (L f)
  apply ge_of_tendsto he
  filter_upwards [hbig] with n hbound
  let M : (ℕ → ℝ) →L[ℝ] ℝ := L + (A/R^n) • ContinuousLinearMap.proj n
  have hm (g : ℕ → ℝ) : M g = L g + A * g n / R^n := by
    change L g + A/R^n*g n = _
    ring
  have hu : 0 ≤ M f := by
    apply h.eval
    intro t ht
    rw [hm,atom,mul_div_assoc,←div_pow]
    rcases le_total R t with hr'|hr'
    · linarith only [hbound t hr']
    · exact add_nonneg (hp _ ⟨ht,hr'⟩) (by positivity)
  rw [hm] at hu
  rw [div_pow,←mul_div_assoc]
  exact hu.trans (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg n) hA) (by positivity)) _)
end Lag
