module
public import Range.Weights
@[expose] public section
noncomputable section
namespace SignRange
open Finset
variable {R : Type*} [CommRing R]

def chain (y : ℕ → R) (z : R) : ℕ → R
  | 0 => 1
  | 1 => z
  | m+2 => (if m%2=0 then 1 else z) * chain y z (m+1) - 2*y (m/2)*chain y z m

def prev (y : ℕ → R) (i : ℕ) := if i=0 then 0 else y (i-1)
def link (y : ℕ → R) (z : R) (i : ℕ) := z-2*(prev y i+y i)

theorem chain_prod (y : ℕ → R) (z : R) (hy : ∀ i, y i*y i=0) (n : ℕ) :
    chain y z (2*n) = ∏ i ∈ range n, link y z i := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have h : chain y z (2*n+1) = (z-2*prev y n)*chain y z (2*n) := by
      cases n with
      | zero => simp [chain,prev]
      | succ k =>
        rw [Nat.mul_succ,show 2*k+2+1=2*k+1+2 by omega,chain,
          ite_eq_right (by omega : (2*k+1)%2≠0),show (2*k+1)/2=k by omega,
          show 2*k+1+1=2*k+2 by omega]
        have h1 : y k * chain y z (2*k+2) = y k * chain y z (2*k+1) := by
          rw [chain,ite_eq_left (by omega : (2*k)%2=0),show 2*k/2=k by omega,
            one_mul,mul_sub,← mul_assoc (y k) _ (chain y z (2*k)),mul_left_comm (y k) 2,hy]
          ring
        simp only [prev,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        rw [sub_mul,mul_assoc 2 (y k),← h1]
        ring
    rw [Nat.mul_succ,chain,ite_eq_left (by omega : (2*n)%2=0),show 2*n/2=n by omega,
      h,ih,prod_range_succ,link]
    ring

theorem eval_chain (y : ℕ → R) (z v : R) (f : ℕ → ℤ) (m h : ℕ) (A : R)
    (hm : (m+1)/2≤h)
    (H : ∀ s ⊆ range (m/2),
      A*z^(h- #s)*(∏ i ∈ s, y i)=(f (h- #s):R)*v) :
    A*z^(h-(m+1)/2)*chain y z m=(rook m f h:R)*v := by
  induction m using Nat.strong_induction_on generalizing h A with
  | h m ih =>
    have h0 := H ∅ (empty_subset _)
    simp only [card_empty,prod_empty,mul_one,Nat.sub_zero] at h0
    match m with
    | 0 => simpa [chain,rook] using h0
    | 1 =>
      rw [chain,rook,mul_assoc,← pow_succ,show h-(1+1)/2+1=h by omega,h0]
    | k+2 =>
      have ht := ih (k+1) (by omega) h A (by omega)
        (fun s hs => H s (hs.trans (range_mono (by omega))))
      have hu := ih k (by omega) (h-1) (A*y (k/2)) (by omega) (by
        intro s hs
        have h1 : k/2 ∉ s := fun e => (Nat.lt_irrefl _) (mem_range.mp (hs e))
        have h2 := H (insert (k/2) s) (insert_subset (mem_range.mpr (by omega))
          (hs.trans (range_mono (by omega))))
        rw [card_insert_of_notMem h1,prod_insert h1,show h-(#s+1)=h-1- #s by omega] at h2
        rw [← h2]; ring)
      rw [chain,rook,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,
        mul_assoc (2:R) (rook k f (h-1):R),← hu,← ht]
      rw [show h-1-(k+1)/2=h-(k+2+1)/2 by omega]
      split
      · rw [show h-(k+1+1)/2=h-(k+2+1)/2 by omega]
        ring
      · rw [show h-(k+1+1)/2=h-(k+2+1)/2+1 by omega,pow_succ]
        ring

theorem rook_offset (m b h : ℕ) (f : ℕ → ℤ) (hm : m/2≤h) :
    rook m (fun r => f (r+b)) h = rook m f (h+b) := by
  induction m using Nat.strong_induction_on generalizing h with
  | h m ih =>
    match m with
    | 0 => simp [rook]
    | 1 => simp [rook]
    | k+2 =>
      rw [rook,show rook (k+2) f (h+b) = rook (k+1) f (h+b) - 2*rook k f (h+b-1) by rw [rook],ih (k+1) (by omega) h (by omega),
        ih k (by omega) (h-1) (by omega),show h-1+b=h+b-1 by omega]

theorem eval_both (y w : ℕ → R) (z v A : R) (a b h : ℕ) (hm : a+b≤h)
    (H : ∀ s ⊆ range a, ∀ t ⊆ range b,
      A*z^(h- #s- #t)*(∏ i ∈ s, y i)*(∏ i ∈ t, w i)=(fac (h- #s- #t):R)*v) :
    A*z^(h-(a+b))*chain y z (2*a)*chain w z (2*b) =
      (both (2*a) (2*b) fac h:R)*v := by
  have hh : ∀ s ⊆ range a, A*chain w z (2*b)*z^(h-b- #s)*(∏ i ∈ s, y i) =
      (rook (2*b) fac (h- #s):R)*v := by
    intro s hs
    have hc : #s≤a := (card_le_card hs).trans (card_range _).le
    have ht := eval_chain w z v fac (2*b) (h- #s) (A*(∏ i ∈ s, y i)) (by omega) (by
      intro t e
      rw [show 2*b/2=b by omega] at e
      rw [← H s hs t e]; ring)
    rw [← ht,show h- #s-(2*b+1)/2=h-b- #s by omega]; ring
  have e := eval_chain y z v (fun r => rook (2*b) fac (r+b)) (2*a) (h-b)
    (A*chain w z (2*b)) (by omega) (by
      intro s hs
      rw [show 2*a/2=a by omega] at hs
      have hc : #s≤a := (card_le_card hs).trans (card_range _).le
      rw [hh s hs]
      rw [show h-b- #s+b=h- #s by omega])
  rw [rook_offset (2*a) b (h-b) (rook (2*b) fac) (by omega),Nat.sub_add_cancel (by omega : b≤h),
    show h-b-(2*a+1)/2=h-(a+b) by omega] at e
  rw [both,← e]; ring

end SignRange
