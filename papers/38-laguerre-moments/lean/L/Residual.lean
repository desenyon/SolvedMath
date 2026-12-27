module
public import L.Atom
@[expose] public section
namespace Lag.Pack.Ball

variable {l : ℕ → Prop} {s : ℕ → ℝ} {a b c : Ball l} {x y z : ℝ}

def guardBall (a : Ball l) (t : Bool) : Ball l := ⟨a.w,a.e,a.deps && t⟩
theorem fits_guard {t : Bool} (ha : t = true → Fits s a x) : Fits s (guardBall a t) x := by
  intro h
  have ht := (ok_iff _).mp h
  have hh := Bool.and_eq_true_iff.mp (show (a.deps && t) = true from ht.1)
  exact ha hh.2 ((ok_iff a).mpr ⟨hh.1,ht.2⟩)
def refineBy (a r : Ball l) (d : ℕ) (test : Bool) : Ball l :=
  guardBall (bump a (scale*r.size/d+1)) (r.ok && test && decide (0 < d))

theorem inflate_aux {d n F : ℕ} {u : ℝ} (hd : 0 < d)
    (hu : (d:ℝ)*|u| ≤ n) : |(F:ℝ)*u| ≤ ((F*n/d + 1:ℕ):ℝ) := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast (Nat.lt_mul_div_succ (F*n) hd).le

theorem fits_refine {r : Ball l} {d : ℕ} {test : Bool} {w : ℝ} (hs : Model l s)
    (ha : Fits s a x) (hr : Fits s r w)
    (he : test = true → (d:ℝ)*|y-x| ≤ |scale*w|) :
    Fits s (a.refineBy r d test) y := by
  apply fits_guard
  intro ht
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff] at ht
  have hu := (he ht.1.2).trans (hr.size_le hs ht.1.1)
  exact ha.enlarge (fun _ => inflate_aux ht.2 hu)

variable [DecidablePred l]
def invStep (b z : Ball l) : Ball l := z*(exactNat 2-b*z)
def recip (b : Ball l) : Ball l :=
  let c := plain (scale*scale/b.center)
  b.invStep (b.invStep c)
def ratio (a b : Ball l) : Ball l :=
  let c := (a*b.recip).bare
  c.refineBy (a-b*c) b.floor b.green
instance : Div (Ball l) := ⟨ratio⟩

theorem fits_invStep (hs : Model l s) (hb : Fits s b y) (hc : Fits s c z) :
    Fits s (b.invStep c) (z*((↑(2:ℕ):ℝ)-y*z)) :=
  hc.mul hs ((fits_nat hs 2).sub (hb.mul hs hc))

theorem fits_recip (hs : Model l s) (hb : Fits s b y) : ∃ u, Fits s b.recip u :=
  ⟨_,fits_invStep hs hb (fits_invStep hs hb (fits_plain hs (scale*scale/b.center)))⟩

theorem Fits.div (hs : Model l s) (ha : Fits s a x) (hb : Fits s b y) :
    Fits s (a/b) (x/y) := by
  obtain ⟨u,hu⟩ := fits_recip hs hb
  obtain ⟨z,hz⟩ := (ha.mul hs hu).bare
  refine fits_refine (test:=b.green) (d:=b.floor) hs hz (ha.sub (hb.mul hs hz)) ?_
  intro hg
  have hy := hb.positive hs hg
  rw [green,Bool.and_eq_true_iff,decide_eq_true_iff] at hg
  refine (mul_le_mul_of_nonneg_right (hb.floor_le hs hg.1 hg.2) (abs_nonneg _)).trans_eq ?_
  rw [←abs_of_nonneg (mul_nonneg (Nat.cast_nonneg scale) hy.le),←abs_mul,
    mul_assoc,mul_sub,mul_div_cancel₀ _ hy.ne']

end Lag.Pack.Ball
