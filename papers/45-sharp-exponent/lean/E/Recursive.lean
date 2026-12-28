module
public import E.Match

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n d : ℕ}

theorem pair_bound (odd : (2:F) ≠ 0) (e : m+d=n) (G : ((Fin (m+1) ↪ Fin n) → F) → Prop) :
    av (fun A : Arr F n (m+2) => ind (Bad A)*pairs (prof A) G) ≤
    ind (G 0)*beta F n m + cap (size F) d * beta F n (m+1) +
    beta F n (m+2)/((m:ℝ)+2) := by
  let L := ind (G 0)*beta F n m + cap (size F) d * beta F n (m+1)
  have l : 0 ≤ L := add_nonneg (mul_nonneg (ind_nonneg _) (beta_nonneg _ _ _))
    (mul_nonneg (cap_nonneg (by linarith [size_ge F]) _) (beta_nonneg _ _ _))
  have a (i j : Fin (m+2)) : av (fun A : Arr F n (m+2) => agree A G i j) ≤
      L + beta F n (m+2) * ind (j=i) := by
    by_cases h : j=i
    · rw [yes h,mul_one]
      apply le_trans _ (le_add_of_nonneg_left l)
      exact av_le fun _ => ind_mono And.left
    rw [no h,mul_zero,_root_.add_zero]
    exact distinct_pair odd e G i j (Ne.symm h)
  have u (A : Arr F n (m+2)) : ind (Bad A) * pairs (prof A) G =
      av (fun i => av (fun j => agree A G i j)) := by
    unfold pairs
    rw [← av_mul]
    apply av_eq
    intro i
    rw [← av_mul]
    exact av_eq fun j => (ind_and _ _).symm
  rw [av_eq u,av_swap]
  apply av_bound
  intro i
  rw [av_swap]
  apply le_trans (av_le (a i))
  rw [av_add,av_const,av_mul,av_one,size,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,
    ← mul_div_assoc,mul_one]

theorem simple_rec (odd : (2:F) ≠ 0) (e : m+d=n) :
    beta F (n+1) (m+2) ≤ beta F n m + cap (size F) d * beta F n (m+1) +
    beta F n (m+2)/((m:ℝ)+2) := by
  apply (next_beta _ _ _).trans
  have h := pair_bound odd e (fun _ => True)
  rw [yes trivial,one_mul] at h
  exact (av_le fun A => mul_le_mul_of_nonneg_left (collision (prof A)) (ind_nonneg (Bad A))).trans h

theorem long_rec (odd : (2:F) ≠ 0) (e : m+d=n) (hd : 0<d) {t : ℝ} (ht : 0<t) (hu : t<1) :
    (1-t)*beta F (n+1) (m+2) ≤
    (1/size F + 2/size F ^ (d-1) + (1/t) * cap (size F) d) * beta F n (m+1) +
    (1/t) * (beta F n (m+2)/((m:ℝ)+2)) := by
  have h := pair_bound odd e (fun v => v ≠ 0)
  rw [no (not_not.mpr rfl),zero_mul,zero_add] at h
  have w (A : Arr F n (m+2)) : (1-t)*(ind (Bad A)*chance (prof A)) ≤
      (1/size F)*zeros (prof A) + ind (emptySpan (prof A)) +
        (1/t)*(ind (Bad A)*pairs (prof A) (· ≠ 0)) := by
    by_cases b : Bad A
    · rw [yes b,one_mul,one_mul]
      exact refined _ ht
    rw [no b,zero_mul,zero_mul,mul_zero,mul_zero,_root_.add_zero]
    exact add_nonneg (mul_nonneg (one_div_nonneg.mpr (size_pos F).le)
      (av_nonneg fun _ => ind_nonneg _)) (ind_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (next_beta F n (m+1)) (sub_nonneg.mpr hu.le))
  rw [← av_mul]
  apply le_trans (av_le w)
  rw [av_add,av_add,av_mul,av_zeros,av_mul]
  have g : m+1+(d-1)=n := by omega
  apply le_trans (add_le_add (add_le_add (le_refl _) (empty_bound F g))
    (mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr ht.le)))
  exact le_of_eq (by ring)
