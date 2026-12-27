module
public import L.Ball
@[expose] public section
namespace Lag.Pack.Ball
open Finset

variable {l : ℕ → Prop} {s : ℕ → ℝ} {a b : Ball l} {x y : ℝ} {f g : Family}

theorem charge_bound (hs : Model l s) (hf : Code l a.w f) (hg : Code l b.w g)
    (ef : |scale*x-bill s f| ≤ a.e) (eg : |scale*y-bill s g| ≤ b.e) :
    |scale*(scale*(x*y))-bill s (mixed f g)| ≤ charge a b := by
  have h : |(scale:ℝ)*y| ≤ mass g+(b.e:ℝ) := by
    calc
      _ = |bill s g + (scale*y-bill s g)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (bill_bound hs g) eg)
  rw [charge,m,m,hf.weight,hg.weight,bill_mul hs.toChart hf.support hg.support]
  push_cast
  rw [show (scale:ℝ)*(scale*(x*y))-bill s f*bill s g =
    (scale*x-bill s f)*(scale*y)+bill s f*(scale*y-bill s g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (bill s f)]
  exact add_le_add (mul_le_mul ef h (abs_nonneg _) (by positivity))
    (mul_le_mul (bill_bound hs f) eg (abs_nonneg _) (by positivity))

variable [DecidablePred l]

theorem error_bound (hs : Model l s) (f : Family) :
    |bill s f - scale * bill s (trim l f)| ≤
      (mass (f - retain l f) : ℝ) + width * (scale:ℝ) := by
  have h := (bill_bound hs _).trans
    (Nat.cast_le.mpr (round_mass l f))
  have k := bill_bound hs (f-retain l f)
  rw [bill_sub] at k
  have e : bill s (fun i => retain l f i - (scale:ℤ) * trim l f i) =
      bill s (retain l f) - scale * bill s (trim l f) := by
    simp only [bill,mul_sum,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_mul,sum_sub_distrib,
      mul_assoc]
  rw [e,Nat.cast_mul] at h
  rw [←sub_add_sub_cancel (bill s f) (bill s (retain l f)) (scale * bill s (trim l f))]
  exact (abs_add_le _ _).trans (add_le_add k h)

theorem budget (a b : Ball l) :
    (charge a b:ℝ) + (waste l (prodWord a.w b.w) : ℝ) + width*(scale:ℝ)
    ≤ scale * ((a*b).e:ℝ) := by
  have h : charge a b + waste l (prodWord a.w b.w) + width*scale ≤
      scale * (a*b).e := by
    let t := charge a b + waste l (prodWord a.w b.w)
    change t + width * scale ≤ scale * (t/scale + 1 + width)
    rw [Nat.mul_add, Nat.mul_comm scale width]
    exact Nat.add_le_add_right (Nat.lt_mul_div_succ t scale_pos).le _
  exact_mod_cast h

theorem Fits.mul (hs : Model l s) (ha : Fits s a x) (hb : Fits s b y) :
    Fits s (a*b) (x*y) := by
  intro h
  obtain ⟨hd,hw⟩ := (ok_iff _).mp h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from hd)
  obtain ⟨f,hf,ef⟩ := ha hu
  obtain ⟨g,hg,eg⟩ := hb hv
  refine ⟨_,hf.mul hg hs.toChart hw,?_⟩
  have hp : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,mul_sub]
  have e := charge_bound hs hf hg ef eg
  have k := error_bound hs (mixed f g)
  rw [←hf.lost hg hs.toChart] at k
  refine le_trans ?_ (budget a b)
  rw [add_assoc]
  exact (abs_sub_le _ (bill s (mixed f g)) _).trans (add_le_add e k)

end Lag.Pack.Ball
