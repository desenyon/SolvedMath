module
public import Spine.Moment

@[expose] public section
namespace Spine
open Finset Real
variable {p t : ℝ} {k d n q m : ℕ}

theorem slack {K D : ℝ} (hk : 1 ≤ K) (ht : 0 < t) (ht' : t < 1)
    (hp : p * D ≤ (1 - 6*t) * K) :
    K*D*(p*(t/(1-t))) + (1+K)*(t^2*K/2) < t*((1-3*t)*K^2) := by
  have hk' : 0 < K := by linarith
  have h1 : p*D*(t/(1-t)) ≤ (1-5*t)*K*t := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-t)]
    linarith only [mul_le_mul_of_nonneg_right hp ht.le,
      show (0:ℝ) ≤ t^3*K by positivity]
  linarith only [mul_le_mul_of_nonneg_left h1 hk'.le,
    mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ t^2*K by positivity),
    show (0:ℝ) < t^2*K^2 by positivity]

theorem budget (hk : 0 < k) (hn : n ≤ m) (hm : 0 < m)
    (hq : 0 < q) (ht : 0 < t) (ht' : t < 1)
    (hp : p*d ≤ (1-6*t)*k) (hl : log q ≤ t^2*k/2) :
    (q:ℝ)^n * ((q:ℝ)^k)^m * exp (m*(k*d)*(p*(t/(1-t)))) <
      exp (t*(m*((1-3*t)*k^2))) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n:ℝ) ≤ m := by exact_mod_cast hn
  have e : (q:ℝ)^n * ((q:ℝ)^k)^m = exp ((n+(m:ℝ)*k)*log q) := by
    rw [add_mul,mul_assoc,exp_add,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log hq']
  rw [e,← exp_add,exp_lt_exp]
  linarith only [mul_lt_mul_of_pos_left (slack hk' ht ht' hp) hm',
    mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ n+(m:ℝ)*k by positivity),
    mul_le_mul_of_nonneg_right hn' (show (0:ℝ) ≤ t^2*k/2 by positivity)]

variable {C D : Type} [Fintype C] [Inhabited C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] {U : Family C k}

theorem pack (B : (Fin n → C) → (Fin k → C) → Finset D)
    (hc : ∀ x ∈ U, #(starSet U x) ≤ k*d)
    (hB : ∀ y x, (#(B y x):ℝ) ≤ p * Fintype.card D)
    (hk : 0 < k) (ht : 0 < t) (ht' : t < 1) (hkt : 1 ≤ t*k)
    (hpos : 0 ≤ p) (hp : p*d ≤ (1-6*t)*k)
    (hl : log (Fintype.card C) ≤ t^2*k/2)
    (hb : ((n:ℝ)+1)*(k*d) ≤ t*(k:ℝ)^k) :
    ∃ u : (Fin k → C) → D, ∀ y, ∀ T ⊆ hits (B y) U u, ¬ deficient T := by
  let m := n+1
  let I := (Fin n → C) × (Fin m → Fin k → C)
  let F := fun (i : I) (u : (Fin k → C) → D) =>
    exp (t * #(hits (B i.1) (zone U i.2) u))
  let a := exp (m*(k*d)*(p*(t/(1-t))))
  let b := exp (t*(m*((1-3*t)*k^2)))
  have hs : ∀ i, (∑ u, F i u) ≤ Fintype.card ((Fin k → C) → D) * a := by
    intro i
    apply (moment_bound _ _ (hB i.1) ht.le ht').trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    have hh : (#(zone U i.2):ℝ) ≤ m*((k:ℝ)*d) := by exact_mod_cast zone_cap i.2 hc
    exact mul_le_mul_of_nonneg_right hh
      (mul_nonneg hpos (div_nonneg ht.le (by linarith)))
  have hh : (Fintype.card I:ℝ) * a < b := by
    simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact budget hk (Nat.le_succ n) (Nat.succ_pos n) Fintype.card_pos ht ht' hp hl
  obtain ⟨u,hu⟩ := simultaneous F (fun i u => (exp_pos _).le) hs hh
  refine ⟨u,?_⟩
  intro y T hT h
  have hsub : T ⊆ U := hT.trans (filter_subset ..)
  obtain ⟨w,hw⟩ := zones (m:=m) hk h hsub hc ht ht' hkt (by simpa [m] using hb)
  have hw' : T ∩ zone U w ⊆ hits (B y) (zone U w) u := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨he,(mem_filter.mp (hT hz)).2⟩
  apply (hu (y,w)).not_ge
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (hw.trans (by exact_mod_cast card_le_card hw')) ht.le
