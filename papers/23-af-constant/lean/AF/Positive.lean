module
public import AF.Pair
public import AF.PairCost

@[expose] public section
noncomputable section
namespace AF
open Complex Function
open scoped ComplexOrder
variable {J : Type} [DecidableEq J] {i j : J} {f : (J → ℂ) → ℂ}

structure Good (f : (J → ℂ) → ℂ) : Prop where
  cont : Continuous f
  lin : linearVar f
  stable : Stable f
  pos : ∀ z : J → ℝ, (∀ i, 0 ≤ z i) → 0 ≤ f (fun i => z i)

theorem slope_pos {a b : ℂ} (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ a+b*x) : 0 ≤ b := by
  have ha : 0 ≤ a := by simpa using h 0 le_rfl
  have h₁ : 0 ≤ a+b := by simpa using h 1 zero_le_one
  rw [Complex.nonneg_iff] at ha h₁ ⊢
  refine ⟨?_,by simp only [add_im] at h₁; linarith⟩
  by_contra! hh
  have ht : 0 ≤ -(a.re+1)/b.re := div_nonneg_of_nonpos (by linarith) hh.le
  have hl := (Complex.nonneg_iff.mp (h _ ht)).1
  simp only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,mul_div_cancel₀ _ hh.ne] at hl
  linarith

theorem pin_pos (hf : Good f) (i j : J) (z : J → ℝ) (hz : ∀ l, 0 ≤ z l)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pin i j x y f (fun i => z i) := by
  have he : update (update (fun i => (z i:ℂ)) i x) j y =
      fun l => ((update (update z i x) j y l):ℂ) := by
    funext l
    by_cases h : l=j
    · simp [h]
    rw [update_of_ne h,update_of_ne h]
    by_cases e : l=i
    · simp [e]
    rw [update_of_ne e,update_of_ne e]
  unfold pin
  rw [he]
  apply hf.pos
  intro l
  by_cases h : l=j
  · simpa [h]
  rw [update_of_ne h]
  by_cases e : l=i
  · simpa [e]
  rw [update_of_ne e]; exact hz l

theorem pin_coeffs (hf : Good f) (i j : J) (z : J → ℝ) (hz : ∀ l, 0 ≤ z l) :
    (0 ≤ pin i j 0 0 f (fun i => z i)) ∧
    (0 ≤ dx i j f (fun i => z i)) ∧ (0 ≤ dy i j f (fun i => z i)) ∧
      (0 ≤ dxy i j f (fun i => z i)) := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :=
    le_trans (pin_pos hf i j z hz hx hy) (pin_formula hf.lin i j (fun i => z i) x y).le
  have he : ∀ y : ℝ, 0 ≤ y →
      0 ≤ dx i j f (fun i => z i) + dxy i j f (fun i => z i)*y := by
    intro y hy
    apply slope_pos (a:=pin i j 0 0 f (fun i => z i) + dy i j f (fun i => z i)*y)
    intro x hx
    convert h x y hx hy using 1
    ring
  refine ⟨by simpa using h 0 0 le_rfl le_rfl,by simpa using he 0 le_rfl,
    slope_pos (a:=pin i j 0 0 f (fun i => z i)) ?_,slope_pos he⟩
  intro y hy
  simpa using h 0 y le_rfl hy

theorem elim_pos (hf : Good f) (i j : J) (z : J → ℝ) (hz : ∀ l, 0 ≤ z l) :
    0 ≤ elim i j f (fun i => z i) := by
  obtain ⟨_,h₁,h₂,_⟩ := pin_coeffs hf i j z hz
  exact add_nonneg h₁ h₂

theorem elim_cost (hf : Good f) (i j : J) (z : J → ℝ) (hz : ∀ l, 0 ≤ z l)
    {u v K : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (h : ∀ x y : ℝ, 0 < x → 0 < y →
      Real.exp (K+u*Real.log x+v*Real.log y) ≤ (pin i j x y f (fun i => z i)).re) :
    Real.exp (K+u*Real.log u+v*Real.log v) ≤ (elim i j f (fun i => z i)).re := by
  obtain ⟨ha,hb,hc,hd⟩ := pin_coeffs hf i j z hz
  have toRe (w : ℂ) (h : 0 ≤ w) : w = (w.re:ℂ) := by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp h).2.symm]
  have hh := rayleigh hf.lin hf.cont hf.stable i j z
    (toRe _ ha) (toRe _ hb) (toRe _ hc) (toRe _ hd)
  rw [elim,add_re]
  apply pair_cost hu hv hs (nonneg_iff.mp ha).1 (nonneg_iff.mp hb).1
    (nonneg_iff.mp hc).1 (nonneg_iff.mp hd).1 hh
  intro x y hx hy
  have hg := h x y hx hy
  rw [pin_formula hf.lin] at hg
  simpa only [add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using hg
