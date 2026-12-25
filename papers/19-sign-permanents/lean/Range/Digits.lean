module
public import Range.Ratio
public import Range.Output
@[expose] public section
namespace SignRange
open Finset
variable {k : ℕ}
abbrev Digit (k : ℕ) := Fin k → Bool

theorem bin_step (f : Digit (k+1)) :
    bin f=bin (fun i : Fin k => f i.castSucc)+sign (f (Fin.last k))*2^k := by
  rw [bin,Fin.sum_univ_castSucc]
  rfl

theorem bin_bound (f : Digit k) : -(2:ℤ)^k < bin f ∧ bin f < 2^k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [bin_step,pow_succ]
    have h := ih fun i : Fin k => f i.castSucc
    unfold sign
    split <;> omega

theorem bin_inj (k : ℕ) : Function.Injective (bin (k:=k)) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro f g e
    rw [bin_step,bin_step g] at e
    have h := bin_bound fun i : Fin k => f i.castSucc
    have h' := bin_bound fun i : Fin k => g i.castSucc
    have he : f (Fin.last k) = g (Fin.last k) := by
      cases ef : f (Fin.last k) <;> cases eg : g (Fin.last k) <;>
        simp [ef,eg,sign] at e ⊢ <;> omega
    rw [he] at e
    have hq := ih (add_right_cancel e)
    funext i
    exact Fin.lastCases he (fun t => congrFun hq t) i

theorem bin_not (f : Digit k) : bin (fun i => !(f i))= -bin f := by
  rw [bin,bin,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases e : f i <;> simp [sign]

def terms (h L : ℕ) (f : ℕ → Digit k) (b : ℕ) :=
  ∑ i ∈ range b, bin (f i) * weight L h (2*i)

theorem separated {h L : ℕ} (hh : 10*L+20≤h) (hk : 4*2^k+2≤h)
    (f g : ℕ → Digit k) (b : ℕ) (hb : 4*b≤L) :
    (∀ i < b, f i=g i) ∨
      (0<b ∧ weight L h (2*(b-1)) ≤ 2*|terms h L f b-terms h L g b|) := by
  induction b with
  | zero => left; simp
  | succ b ih =>
    let W := weight L h (2*b)
    have hw : 0<W := weight_pos hh (by omega)
    have ht : terms h L f (b+1)-terms h L g (b+1) =
        terms h L f b-terms h L g b+(bin (f b)-bin (g b))*W := by
      simp only [terms,sum_range_succ,W]
      ring
    rcases ih (by omega) with e|⟨hp,he⟩
    · by_cases hne : f b=g b
      · left
        intro i hi
        by_cases eq : i=b
        · rwa [eq]
        · exact e i (by omega)
      right
      have hq : terms h L f b=terms h L g b :=
        sum_congr rfl fun i hi => by rw [e i (mem_range.mp hi)]
      have he : bin (f b)≠bin (g b) := (bin_inj _).ne hne
      rw [ht,hq,sub_self,zero_add,abs_mul,abs_of_pos hw]
      have ha : W ≤ |bin (f b)-bin (g b)| * W := le_mul_of_one_le_left hw.le (by have ht := abs_pos.mpr (sub_ne_zero.mpr he); omega)
      exact ⟨by omega,show W≤_ from by omega⟩
    right
    have hq := weight_step (j:=2*(b-1)) hh (by omega)
    rw [show 2*(b-1)+2=2*b by omega] at hq
    have hk' : (4:ℤ)*2^k+2≤h := by exact_mod_cast hk
    have hb' : |bin (f b)-bin (g b)|≤(2:ℤ)*2^k := by
      have := bin_bound (f b)
      have := bin_bound (g b)
      exact abs_le.mpr (by omega)
    have ht' := abs_add_le (terms h L f (b+1)-terms h L g (b+1))
      (-((bin (f b)-bin (g b))*W))
    rw [ht,add_neg_cancel_right,abs_neg,abs_mul,abs_of_pos hw] at ht'
    rw [ht]
    refine ⟨by omega,show W≤_ from ?_⟩
    change (h:ℤ)*W ≤ _ at hq
    linarith [mul_le_mul_of_nonneg_right hk' hw.le,mul_le_mul_of_nonneg_right hb' hw.le]

end SignRange
