module
public import M.Chord

@[expose] public section
noncomputable section
namespace Modulus
open Real

def payment (x s : ℝ) := ordinate x + slope x*(s-log (rate x))

theorem tangent_pair {x y s m r w : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hs : slope x ≤ m) (ht : m ≤ slope y)
    (he : w < payment x s) (hf : w < payment y s) :
    m*(log r-s)+w < lower r := by
  unfold payment at *
  rcases le_total (log r) s with hl|hl
  · linarith [mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hl),tangent hx hr]
  · linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hl),tangent hy hr]

structure Band where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

namespace Band
variable (B : Band)

def offset (m : ℝ) := B.a*m+B.b
def charge (m : ℝ) := B.c*m+B.d

def holds (l r : ℚ) := ∀ m : ℝ, l ≤ m → m ≤ r → meets m (B.offset m) (B.charge m)

theorem join {l z r : ℚ} (h : B.holds l z) (k : B.holds z r) : B.holds l r := by
  intro m hl hr
  exact (le_total m (z:ℝ)).elim (h m hl) (fun hm => k m hm hr)

def edge (s q m : ℝ) := entropyLine q m + curve m (B.offset m) - B.charge m + m*s

theorem interpolate {l r m s q w : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hle : -l ≤ B.offset l) (hlu : B.offset l ≤ l)
    (hre : -r ≤ B.offset r) (hru : B.offset r ≤ r)
    (hm : l ≤ m) (hm' : m ≤ r) (hq : 0 < q) (hq' : q < 1)
    (a : B.edge s q l < w) (b : B.edge s q r < w) :
    entropy2 m + curve m (B.offset m) - B.charge m + m*s < w := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := mix hm hm'
  have eq : B.offset m = u * B.offset l + v * B.offset r := by
    unfold offset
    rw [he]
    linear_combination -(B.b:ℝ) * hs
  have hh := curve_chord (hm.trans (hm'.trans hr)) hr hle hlu hre hru hu hv hs he eq
  have lowerE := upper_line (hl.trans hm) (hm'.trans hr) hq hq'
  have eq' : entropyLine q m - B.charge m + m*s =
      u*(entropyLine q l - B.charge l + l*s) + v*(entropyLine q r - B.charge r + r*s) := by
    unfold charge entropyLine
    rw [he]
    linear_combination (log (1-q)+(B.d:ℝ)) * hs
  have lt : u*B.edge s q l + v*B.edge s q r < w := by
    calc
      _ < u*w + v*w := by
        rcases hu.eq_or_lt with hz|hz
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le hu)
            (mul_lt_mul_of_pos_left b (by linarith))
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a hz)
            (mul_le_mul_of_nonneg_left b.le hv)
      _ = w := by rw [←add_mul,hs,one_mul]
  unfold edge at lt
  linarith only [lt,hh,lowerE,eq']

theorem slab {l r : ℚ} {s q x y : ℝ}
    (hl : 0 ≤ (l:ℝ)) (hr : (r:ℝ) ≤ 1)
    (hle : -(l:ℝ) ≤ B.offset l) (hlu : B.offset l ≤ l)
    (hre : -(r:ℝ) ≤ B.offset r) (hru : B.offset r ≤ r)
    (hq : 0 < q) (hq' : q < 1) (hx : 0 < x) (hy : 0 < y)
    (hs : slope x ≤ l) (ht : (r:ℝ) ≤ slope y)
    (ax : B.edge s q l < payment x s) (bx : B.edge s q r < payment x s)
    (ay : B.edge s q l < payment y s) (by' : B.edge s q r < payment y s) :
    B.holds l r := by
  intro m hm hm' t ht'
  have h {w : ℝ} := B.interpolate (w:=w) (s:=s) hl hr hle hlu hre hru hm hm' hq hq'
  have he := tangent_pair hx hy ht' (hs.trans hm) (hm'.trans ht)
    (h ax bx) (h ay by')
  linarith

end Band
end Modulus
