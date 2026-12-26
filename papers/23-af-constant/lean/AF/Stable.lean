module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace AF
open Complex Filter Function Topology Finset

def plane {J : Type} (z : J → ℂ) : Prop := ∀ i, 0 < (z i).im
def Stable {J : Type} (f : (J → ℂ) → ℂ) : Prop := ∀ z, plane z → f z ≠ 0
def linearVar {J : Type} [DecidableEq J] (f : (J → ℂ) → ℂ) :=
  ∀ z i x, f (update z i x) =
    f (update z i 0) + (f (update z i 1) - f (update z i 0)) * x

variable {J : Type} [DecidableEq J] {z : J → ℂ} {f : (J → ℂ) → ℂ}

theorem plane_upd (hz : plane z) (i : J) {x : ℂ} (hx : 0 < x.im) :
    plane (update z i x) := by
  intro j
  by_cases e : j = i
  · simpa [e] using hx
  rw [update_of_ne e]; exact hz j

theorem linear_at (hf : linearVar f) (z : J → ℂ) (i : J) (x : ℂ) :
    f (update z i x) = f z + (f (update z i 1)-f (update z i 0))*(x-z i) := by
  have h := hf z i (z i)
  rw [update_eq_self] at h
  rw [hf z i x]; linear_combination -h

theorem plane_eventually {L : Type} {l : Filter L} {g : L → ℂ} {u : ℂ}
    (h : Tendsto g l (𝓝 u)) (hu : 0 < u.im) : ∀ᶠ a in l, 0 < (g a).im :=
  (Complex.continuous_im.continuousAt.tendsto.comp h).eventually (lt_mem_nhds hu)

theorem limit_zero {L : Type} {l : Filter L} [l.NeBot] {g : L → (J → ℂ) → ℂ}
    (hg : ∀ᶠ t in l, Stable (g t) ∧ linearVar (g t))
    (hl : ∀ z, Tendsto (fun t => g t z) l (𝓝 (f z))) (hf : linearVar f)
    (hz : plane z) (h : f z = 0) (i : J) (x : ℂ) : f (update z i x) = 0 := by
  let D := fun t => g t (update z i 1)-g t (update z i 0)
  have hd : Tendsto D l (𝓝 (f (update z i 1)-f (update z i 0))) :=
    (hl _).sub (hl _)
  by_cases e : f (update z i 1) - f (update z i 0) = 0
  · rw [linear_at hf,h,e,zero_mul,add_zero]
  have hc : Tendsto (fun t => z i - g t z / D t) l (𝓝 (z i)) := by
    have hh := (tendsto_const_nhds (x:=z i) (f:=l)).sub ((hl z).div hd e)
    simpa only [Pi.div_apply,h,zero_div,sub_zero] using hh
  obtain ⟨t,⟨hs,ha⟩,ht,hp⟩ :=
    (hg.and ((hd.eventually_ne e).and (plane_eventually hc (hz i)))).exists
  apply False.elim
  apply hs _ (plane_upd hz i hp)
  rw [linear_at ha]
  change g t z + D t * (z i - g t z / D t - z i) = 0
  field_simp; ring

theorem zeros_extend [Fintype J] {ok : (J → ℂ) → Prop}
    (step : ∀ z, ok z → ∀ i x, 0 < x.im → ok (update z i x))
    (h : ok z) (w : J → ℂ) (hw : plane w) : ok w := by
  have hs (s : Finset J) : ok (fun i => if i ∈ s then w i else z i) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      convert step _ ih i (w i) (hw i) using 1
      funext j
      by_cases e : j=i <;> simp [e,update_of_ne]
  simpa using hs univ

theorem extend_to_all [Fintype J] (hf : linearVar f)
    (hz : ∀ z, plane z → f z = 0) : ∀ z, f z = 0 := by
  have hs (s : Finset J) : ∀ z : J → ℂ, (∀ i ∉ s, 0 < (z i).im) → f z = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun z h => hz z fun i => h i (notMem_empty _)
    | @insert i s hi ih =>
      intro z h
      have hh (x : ℂ) (hx : 0 < x.im) : f (update z i x) = 0 := by
        apply ih
        intro j hj
        by_cases he : j=i
        · simpa [he]
        rw [update_of_ne he]; exact h j (by simp [he,hj])
      have a := hh I (by simp)
      have b := hh (I+1) (by simp)
      rw [linear_at hf] at a b
      linear_combination (I+1-z i)*a - (I-z i)*b
  exact fun z => hs univ z (by simp)

theorem stable_limit [Fintype J] {L : Type} {l : Filter L} [l.NeBot]
    {g : L → (J → ℂ) → ℂ} (hg : ∀ᶠ t in l, Stable (g t) ∧ linearVar (g t))
    (hl : ∀ z, Tendsto (fun t => g t z) l (𝓝 (f z))) (hf : linearVar f) :
    Stable f ∨ ∀ z, f z = 0 := by
  by_cases hs : Stable f
  · exact .inl hs
  unfold Stable at hs
  push Not at hs
  obtain ⟨z,hz,h⟩ := hs
  have step : ∀ z, (plane z ∧ f z = 0) → ∀ i (x : ℂ), 0 < x.im →
      (plane (update z i x) ∧ f (update z i x) = 0) :=
    fun _ h i x hx => ⟨plane_upd h.1 i hx,limit_zero hg hl hf h.1 h.2 i x⟩
  exact .inr (extend_to_all hf fun w hw =>
    (zeros_extend (ok:=fun z => plane z ∧ f z = 0) step ⟨hz,h⟩ w hw).2)
