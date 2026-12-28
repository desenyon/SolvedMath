module
public import J.Octagon

@[expose] public section
noncomputable section
namespace Web

theorem margin {p : ℝ} (hp : 10^13 ≤ p) :
    c*(0.5002*p+1)*(0.2499*p) <
      p/2*(p*(c/8-3.15/10^8)*2 - 12 - (0.5002*p+1)/10^12)
        - (0.5002*p)^2 * tax - 0.2499*p*(0.5002*p)*cost + p*(0.5002*p)*gain := by
  have h1 : 0 < p := by linarith
  have h2 : 10^13*p ≤ p^2 := by nlinarith
  have h3 : 0 < p^2/8 - (0.5002*p+1)*(0.2499*p) := by linarith
  have ha := mul_lt_mul_of_pos_right c_bound h3
  norm_num [gain,tax,cost,s,a]
  linarith only [ha,h1,h2]

theorem combine {p n r A B D E : ℝ}
    (hp : 10^13 ≤ p) (hn : n = 0.5002*p) (hr : r+1 = 0.2499*p)
    (ha : p*(p*(c/8-3.15/10^8)*2 - 12 - (n+1)/10^12) ≤ A)
    (hb : -n^2*(2*tax) ≤ B)
    (hd : n*(-cost) ≤ D)
    (he : E ≤ p*(-n*gain)) :
    c*(n+1)*(r+1) < A/2 + B/2 + (r+1/2)*D - E := by
  have h0 := margin hp
  rw [←hn,←hr] at h0
  have h1 : 0 ≤ r+1/2 := by linarith
  have h2 : 0 ≤ n*cost := mul_nonneg (by linarith) (by norm_num [cost,s])
  linarith only [ha,hb,he,h0,h2,mul_le_mul_of_nonneg_left hd h1]
