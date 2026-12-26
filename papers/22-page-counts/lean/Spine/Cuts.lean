module
public import Spine.Window

@[expose] public section
namespace Spine

variable {d A e m y D F c : ℕ}

theorem cap_pair (hd : 2 ≤ d) (hd' : D = (d+1)^d) (hf : F = (d+1)^(d-1))
    {x y : ℕ} (hx : x ≤ D-F) (hy : y ≤ D-F) (h : D ≤ x+y+F) :
    gain d x + gain d y ≤ gain d (D-F) + gain d (x+y-(D-F)) := by
  obtain ⟨n,hn⟩ := last_face hd
  rw [← hd',← hf] at hn
  rw [← hn] at hx hy ⊢
  exact gain_pair hx hy (by omega)

theorem cut_size (hd : 2 ≤ d) (hd' : D = (d+1)^d) (hf : F = (d+1)^(d-1))
    (hw : Window d A) (he : e < d^2)
    (hc : c = threshold d + e)
    (hu : (d+2)*m ≤ (d+1)*D+c)
    (hbad : 0 < gain d m + gain (d+1) ((d+1)*D+c-m)) :
    m < c+A := by
  obtain ⟨ha,hb,_,_,_,far⟩ := hw e he
  rw [← hd',← hc] at ha
  rw [← hf] at hb
  rw [← hc,← hd',← hf] at far
  have hmD : m+A ≤ D := by
    apply le_of_mul_le_mul_left _ (show 0 < d+2 by omega)
    rw [mul_add]
    nlinarith only [hu,ha]
  by_contra! hh
  let h := m-c
  have em : m = c+h := by unfold h; omega
  have step : (d+1)*D+c-m = (d+1)^(d+1)-h := by
    rw [pow_succ',← hd']; omega
  have hcut := cut_gain (k:=d+1) (h:=h) (by omega) (by rw [Nat.add_sub_cancel,← hd']; omega)
  rw [Nat.add_sub_cancel,show d+1-2=d-1 by omega,← hd',← hf] at hcut
  rw [step,hcut] at hbad
  have hle : F ≤ D := by
    rw [hd',hf]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hl : h ≤ F
  · have := far h (by omega) hl
    rw [← em] at this; omega
  by_cases hg : m ≤ D-F
  · have h1 := cap_pair hd hd' hf hg (show D-h ≤ D-F by omega) (by omega)
    have h2 := far F (by omega) le_rfl
    rw [show m+(D-h)-(D-F)=c+F by omega] at h1
    omega
  · have h1 := far (D-m) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega : m ≤ D),show c+(D-m)=D-h by omega] at h1
    omega

theorem sum_guard (hd : 2 ≤ d) (hd' : D=(d+1)^d) (hf : F=(d+1)^(d-1))
    (ha : 2*A ≤ F) (he : F+e ≤ d^d)
    (hx : m+A ≤ D) (hy : y+A ≤ D)
    (hl : D ≤ m+y+A) (hu : m+y ≤ D+e) :
    ((d:ℤ)+1)*(gain d m + gain d y) ≤ (D:ℤ)-2*A := by
  have h1 : ∀ z, z ≤ F+e → ((d:ℤ)+1)*gain d z ≤ 0 := by
    intro z hz
    exact mul_nonpos_of_nonneg_of_nonpos (by omega) (gain_cube (by omega) (hz.trans he))
  have h2 : ∀ z, D-F ≤ z → z+A ≤ D → ((d:ℤ)+1)*gain d z ≤ (D:ℤ)-2*A := by
    intro z hz hh
    have g := gain_pre hd (x:=z) (by omega) (by omega)
    omega
  have hle : F ≤ D := by
    rw [hd',hf]; exact Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hm : m ≤ D-F
  · by_cases hb : y ≤ D-F
    · have h := cap_pair hd hd' hf hm hb (by omega)
      apply le_trans (mul_le_mul_of_nonneg_left h (by omega : (0:ℤ) ≤ d+1))
      rw [mul_add]
      exact (add_le_add (h2 _ le_rfl (by omega)) (h1 _ (by omega))).trans_eq (add_zero _)
    · rw [mul_add]
      exact (add_le_add (h1 _ (by omega)) (h2 _ (by omega) hy)).trans_eq (zero_add _)
  · rw [mul_add]
    exact (add_le_add (h2 _ (by omega) hx) (h1 _ (by omega))).trans_eq (add_zero _)

theorem cut_again (hd : 2 ≤ d) (hd' : D = (d+1)^d) (hf : F = (d+1)^(d-1))
    (hw : Window d A) (he : e < d^2)
    (hc : c = threshold d + e) (hm : threshold d ≤ m)
    (hs : m < c+A) (hy : m ≤ 2*y)
    (hu : (d+2)*y ≤ (d+1)*D+c-m) :
    gain d m + gain d y + gain (d+1) ((d+1)*D+c-m-y) ≤ 0 := by
  obtain ⟨ha,hb,hc',he',near,_⟩ := hw e he
  rw [← hd',← hc] at ha
  rw [← hf] at hb he'
  have hY : y+A ≤ D := by
    apply le_of_mul_le_mul_left _ (show 0 < d+2 by omega)
    rw [mul_add]
    have : (d+2)*y ≤ (d+1)*D+c := hu.trans (Nat.sub_le ..)
    nlinarith only [this,ha]
  let h := m+y-c
  have hE : m+y = c+h := by unfold h; omega
  have hh : h ≤ D := by omega
  have step : (d+1)*D+c-m-y = (d+1)^(d+1)-h := by
    rw [pow_succ',← hd',Nat.sub_sub]; omega
  have hcut := cut_gain (k:=d+1) (h:=h) (by omega) (by rw [Nat.add_sub_cancel,← hd']; omega)
  rw [Nat.add_sub_cancel,show d+1-2=d-1 by omega,← hd',← hf] at hcut
  rw [step,hcut]
  have hpair := sum_guard hd hd' hf hb he' hY (y:=D-h) (by omega) (by omega) (by omega)
  have hnear := near m hm (by omega)
  have hg : (D:ℤ)=((d:ℤ)+1)*F := by
    have eq : D=(d+1)*F := by rw [hd',hf,← pow_succ',Nat.sub_add_cancel (by omega)]
    exact_mod_cast eq
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<d+1 by omega)
  rw [mul_add,mul_add,mul_sub,mul_zero,← hg]
  rw [mul_add] at hpair
  omega
