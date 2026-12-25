module
public import Range.Coins
public import Range.Output
@[expose] public section
namespace BinaryRange
open Finset

def goalSize (h : ℕ) : ℤ := 32*((h:ℤ)+3)^6 * fac h
def capacity (h : ℕ) : ℤ := 2048*((h:ℤ)+3)^6

theorem bridge (h : ℕ) (hh : 2≤h) :
    ((h/2:ℕ):ℤ)*(budget h * (((h:ℤ)+1)*fac h)) ≤ goalSize (h-2) := by
  have eq : fac h = ((h:ℤ)*((h:ℤ)-1))*fac (h-2) := by
    rw [fac_step h (by omega),fac_step (h-1) (by omega),show h-1-1=h-2 by omega,
      Nat.cast_sub (by omega : 1≤h),Nat.cast_one,mul_assoc]
  rw [goalSize,budget,eq,Nat.cast_sub hh]
  push_cast
  have hp := fac_pos (h-2)
  calc
    _ ≤ ((h:ℤ)+1)*(32*((h:ℤ)+1)^2*(((h:ℤ)+1)*((((h:ℤ)+1)*((h:ℤ)+1))*fac (h-2)))) := by
      have ha : (0:ℤ)≤(h:ℤ)-1 := by omega
      gcongr <;> omega
    _ = _ := by ring

theorem enough (h : ℕ) :
    ((h/2:ℕ):ℤ)*budget h + 1024*((h:ℤ)+3)^6 ≤ capacity h := by
  have he : ((h/2:ℕ):ℤ)*budget h ≤ 32*((h:ℤ)+3)^3 := by
    unfold budget
    have e : 32*((h:ℤ)+3)^3=((h:ℤ)+3)*(32*((h:ℤ)+3)^2) := by ring
    rw [e]
    gcongr <;> omega
  have hf : ((h:ℤ)+3)^3 ≤ ((h:ℤ)+3)^6 := pow_le_pow_right₀ (by omega) (by decide)
  unfold capacity
  have : 0≤((h:ℤ)+3)^6 := by positivity
  omega

theorem large (h k : ℕ) (hh : h%2=0) (hn : 3≤h) (hk : 0<k)
    (hc : capacity h ≤ 2^(k-1)) (z : ℤ) (hz : goalSize (h-2) ≤ z) (he : z≤goalSize h) :
    Realized (Fin (k+h)) z := by
  obtain ⟨T,hT,ht,g⟩ := cover h 0 (h/2) hh hn (by omega)
  obtain ⟨ha,hb,hd⟩ := E_zero h hn
  have hp : 0 ≤ z-T := by have := bridge h (by omega);omega
  have hq : (z-T)/E h 0 ≤ 1024*((h:ℤ)+3)^6 := by
    have e : z-T ≤ 1024*((h:ℤ)+3)^6*E h 0 := by
      apply le_trans (show z-T≤goalSize h by omega)
      unfold goalSize
      exact (mul_le_mul_of_nonneg_left hd (by positivity : 0≤32*((h:ℤ)+3)^6)).trans (by ring_nf; exact le_rfl)
    apply Int.le_of_mul_le_mul_right _ ha
    exact (Int.ediv_mul_le _ ha.ne').trans e
  have r := g ((z-T)%E h 0) (Int.emod_nonneg _ ha.ne') (by
    apply (Int.emod_lt_of_pos _ ha).trans_le
    apply hb.trans
    unfold fac
    exact_mod_cast Nat.factorial_le (by omega : h≤h+1-2*0))
  have a := r.add (coin (h:=h) (i:=0) (by omega) (Int.ediv_nonneg hp ha.le))
  rw [mul_comm ((z-T)/E h 0), add_assoc, Int.emod_add_mul_ediv, add_sub_cancel] at a
  obtain ⟨d,hd',rfl⟩ := a
  have : NeZero h := ⟨by omega⟩
  refine output hk d fun j => ?_
  have := hd' j
  have := enough h
  omega

theorem interval (n h : ℕ) (hh : h%2=0) (hn : h<n) (hc : capacity h ≤ 2^(n-h-1))
    (z : ℤ) (hz : 0≤z) (he : z≤goalSize h) : Realized (Fin n) z := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hs : h≤2
    · have ha : goalSize h ≤ capacity h := by
        match h with
        | 0 | 1 | 2 => decide
        | a+3 => omega
      exact small n (by omega) _ hz ((he.trans ha).trans
        (hc.trans (pow_le_pow_right₀ (by decide) (by omega))))
    by_cases hg : goalSize (h-2)≤z
    · have := large h (n-h) hh (by omega) (by omega) hc z hg he
      rwa [Nat.sub_add_cancel hn.le] at this
    · have ha : capacity (h-2)≤capacity h := by unfold capacity;gcongr;omega
      exact ih (h-2) (by omega) (by omega) (by omega)
        (ha.trans (hc.trans (pow_le_pow_right₀ (by decide) (by omega)))) (by omega)

end BinaryRange
