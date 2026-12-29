module
public import P.Rescale

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {D E : Data} {p : ℝ} {n j : ℕ}

theorem thin_cap (v : Fin j → ℝ) (p : 0 < size (Fin j)) :
    thin (size (Fin j)) (mom v 2) (mom v 4) ≤ 2*mom v 4/(size (Fin j))^2 := by
  let u := mom v 2 / size (Fin j)
  have t (i : Fin j) : 2*u*(1/v i)^2 ≤ (1/v i)^4 + u^2 := by
    linarith only [sq_nonneg ((1/v i)^2-u)]
  have h := sum_le_sum (s:=univ) fun i _ => t i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  change 2*u*mom v 2 ≤ mom v 4 + size (Fin j)*u^2 at h
  unfold thin
  unfold u at h
  field_simp at h ⊢
  linarith only [h]

def lastThin (D E : Data) := 2*10^16*(cutoff D)^3*D.C^5/E.R

theorem Rescale.thin {v : Fin j → ℝ} (r : Rescale D E p) (q : mom v 4 ≤ D.C*volume D)
    (u : 1 ≤ D.C*D.l*size (Fin j)) :
    E.thinFee (shrunk (cutoff D) v) ≤ lastThin D E := by
  have y := r.top.r.Cp
  have z := r.top.r.lp
  have d := r.top.r.Np
  have e := r.top.hp
  have b := r.ready.Rp
  have a : 0 < size (Fin j) := pos_of_mul_pos_right (zero_lt_one.trans_le u) (mul_pos y z).le
  apply (mul_le_mul_of_nonneg_left (thin_cap (shrunk (cutoff D) v) a) (scale_pos r.ready).le).trans
  rw [scale,r.size_eq,shrunk_mom]
  apply le_trans (b:=10^16*(D.N/cutoff D)/E.R*(2*((cutoff D)^4*(D.C*volume D))/(size (Fin j))^2))
  · gcongr
  rw [volume,lastThin]
  field_simp
  nlinarith only [one_le_pow₀ u (n:=2)]

theorem thin_entry (d : Ready D) (w : Fin n → ℝ) (h : ∀ i, 1 ≤ w i)
    (a : D.N/2 ≤ size (Fin n)) : D.thinFee w ≤ 4*10^16/D.R := by
  have p := d.Np
  have q := d.Rp
  have c : 0 < size (Fin n) := by linarith
  have u : mom w 4 ≤ size (Fin n) := by
    have t (i) : (1/w i)^4 ≤ 1 := pow_le_one₀ (one_div_nonneg.mpr (zero_le_one.trans (h i)))
      (div_le_self zero_le_one (h i))
    simpa [size,mom] using sum_le_sum (s:=univ) fun i _ => t i
  apply (mul_le_mul_of_nonneg_left (thin_cap w c) (scale_pos d).le).trans
  rw [scale]
  field_simp
  nlinarith
