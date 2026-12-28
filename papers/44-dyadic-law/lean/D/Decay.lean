module
public import D.Character
public import D.Base

@[expose] public section
noncomputable section
namespace Dyadic
open Finset Real
variable {q b t : ℕ}

def freq (q : ℕ) := (range q).erase 0

theorem freq_mem : t ∈ freq q ↔ 0<t ∧ t<q := by
  simp [freq,Nat.pos_iff_ne_zero]

def gap (q b : ℕ) := 2 / (exp (rate q b) - 1)

theorem gap_pos (hq : 0 < q) (hb : 0 < b) : 0 < exp (rate q b) - 1 := by
  have hi : 0 < rate q b := by unfold rate; positivity
  linarith [Real.add_one_le_exp (rate q b)]

theorem heat (hq : 0<q) (hb : 0<b) :
    (∑ t ∈ freq q, exp (-rate q b) ^ t) ≤ 1/(exp (rate q b)-1) := by
  let u := exp (rate q b)
  have hu : 0 < u := Real.exp_pos _
  have v := gap_pos hq hb
  change 0 < u-1 at v
  rw [Real.exp_neg,le_div_iff₀ v]
  change (∑ t ∈ freq q, u⁻¹ ^ t) * (u-1) ≤ 1
  have g := geom_sum_mul u⁻¹ q
  rw [← sum_erase_add _ _ (mem_range.mpr hq),pow_zero] at g
  change (∑ t ∈ freq q, u⁻¹ ^ t) * _ ≤ _
  have m : (∑ t ∈ freq q, u⁻¹ ^ t) * (u-1) + u*u⁻¹^q = 1 := by
    unfold freq
    have z := inv_mul_cancel₀ hu.ne'
    linear_combination -u*g + ((∑ i ∈ (range q).erase 0, u⁻¹ ^ i)+1)*z
  linarith [show 0 ≤ u*u⁻¹^q by positivity]

theorem mass_sum (hq : 0<q) (hb : 0<b) :
    (∑ t ∈ freq q, mass q t ^ b) ≤ gap q b := by
  let f := fun t : ℕ => exp (-rate q b) ^ t
  have r : (∑ t ∈ freq q, f (q-t)) ≤ ∑ t ∈ freq q, f t := by
    apply sum_le_sum_of_injOn (fun i => q-i)
    · intro i hi j hj e
      have := freq_mem.mp hi
      have := freq_mem.mp hj
      change q-i=q-j at e
      omega
    · apply image_subset_iff.mpr
      exact fun i hi => freq_mem.mpr (by have := freq_mem.mp hi; omega)
    · exact fun _ _ => le_rfl
    exact fun _ _ _ => by unfold f; positivity
  have e (t : ℕ) (ht : t ∈ freq q) : mass q t ^ b ≤ f t + f (q-t) := by
    have m := freq_mem.mp ht
    rw [mass_cos,Int.cast_natCast]
    by_cases z : 2*t ≤ q
    · exact (cosine_bound hq z b).trans (le_add_of_nonneg_right (by unfold f; positivity))
    have w : π - π * ((q-t:ℕ):ℝ) / q = π * t / q := by
      rw [Nat.cast_sub m.2.le]
      have : (q:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [← w,cos_pi_sub,abs_neg]
    exact (cosine_bound hq (by omega : 2*(q-t) ≤ q) b).trans
      (le_add_of_nonneg_left (by unfold f; positivity))
  apply (sum_le_sum e).trans
  rw [sum_add_distrib,gap,show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add (heat hq hb) (r.trans (heat hq hb))

variable {a : ℤ} {k : ℕ}
theorem odd_cancel (ha : (a:F) ≠ 0) (z : ℤ) (h : (2:ℤ)^k ∣ z*a) : (2:ℤ)^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have u : (2:ℤ) ∣ z*a := dvd_trans (dvd_pow_self _ (by omega)) h
    have v : ((z*a : ℤ) : F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa)
    rw [Int.cast_mul,(two _).resolve_left ha,_root_.mul_one] at v
    have w : (2:ℤ) ∣ z := by simpa using
      (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp v
    obtain ⟨y,rfl⟩ := w
    rw [pow_succ',_root_.mul_assoc] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y (Int.dvd_of_mul_dvd_mul_left (by decide) h))

theorem permute_mass (hq : q=2^k) (ha : (a:F) ≠ 0) (hb : 0<b) :
    (∑ t ∈ freq q, mass q (t*a) ^ b) ≤ gap q b := by
  have h : 0 < q := by rw [hq]; positivity
  have p : 0 < (q:ℤ) := by exact_mod_cast h
  let e (t : ℕ) := ((t*a) % (q:ℤ)).toNat
  have eq (t : ℕ) : (e t : ℤ) = (t*a) % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')
  have inv (t j : ℕ) (ht : t<q) (hj : j<q) (w : e t = e j) : t=j := by
    have z := congrArg Int.ofNat w
    change (e t:ℤ)=(e j:ℤ) at z
    rw [eq,eq,Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,
      ← _root_.sub_mul,hq,Nat.cast_pow,Nat.cast_ofNat] at z
    have u := odd_cancel ha _ z
    have v : (q:ℤ) ∣ (t:ℤ)-j := by simpa [hq] using u
    rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at v
    omega
  apply le_trans _ (mass_sum h hb)
  apply sum_le_sum_of_injOn e
  · exact fun i hi j hj => inv i j (freq_mem.mp hi).2 (freq_mem.mp hj).2
  · apply image_subset_iff.mpr
    intro i hi
    have w := freq_mem.mp hi
    apply freq_mem.mpr
    have u := Int.emod_lt_of_pos ((i:ℤ)*a) p
    have r : e i ≠ e 0 := fun t => w.1.ne' (inv i 0 w.2 h t)
    have z : e 0 = 0 := by simp [e]
    have := eq i
    omega
  · intro i _
    have u : (q:ℤ) ∣ ((i:ℤ)*a) - e i := by
      rw [eq,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
    exact le_of_eq (by rw [mass,mass,χ_mod h u])
  exact fun _ _ _ => pow_nonneg (mass_nonneg _ _) _
