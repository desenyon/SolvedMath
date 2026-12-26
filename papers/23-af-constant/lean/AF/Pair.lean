module
public import AF.Diagonal

@[expose] public section
noncomputable section
namespace AF
open Complex Filter Function Topology Finset
variable {J : Type} [DecidableEq J] {f : (J → ℂ) → ℂ} {i j : J}

def pin (i j : J) (x y : ℂ) (f : (J → ℂ) → ℂ) (z : J → ℂ) :=
  f (update (update z i x) j y)

def dx (i j : J) (f : (J → ℂ) → ℂ) (z : J → ℂ) := pin i j 1 0 f z - pin i j 0 0 f z
def dy (i j : J) (f : (J → ℂ) → ℂ) (z : J → ℂ) := pin i j 0 1 f z - pin i j 0 0 f z
def dxy (i j : J) (f : (J → ℂ) → ℂ) (z : J → ℂ) :=
  pin i j 1 1 f z - pin i j 1 0 f z - dy i j f z
def elim (i j : J) (f : (J → ℂ) → ℂ) (z : J → ℂ) := dx i j f z + dy i j f z

theorem linearVar.fixed (hf : linearVar f) (i : J) (a : ℂ) :
    linearVar (fun z => f (update z i a)) := by
  intro z k x
  by_cases e : k=i
  · simp [e]
  dsimp
  simp only [update_comm e]
  exact hf _ _ _

theorem linearVar.pin (hf : linearVar f) (i j : J) (x y : ℂ) :
    linearVar (AF.pin i j x y f) := (hf.fixed j y).fixed i x

theorem linearVar.elim (hf : linearVar f) (i j : J) : linearVar (AF.elim i j f) :=
  ((hf.pin i j 1 0).sub (hf.pin i j 0 0)).add ((hf.pin i j 0 1).sub (hf.pin i j 0 0))

theorem pin_formula (hf : linearVar f) (i j : J) (z : J → ℂ) (x y : ℂ) :
    pin i j x y f z = pin i j 0 0 f z + dx i j f z*x + dy i j f z*y + dxy i j f z*x*y := by
  have hh (w : ℂ) := (hf.fixed j w) z i x
  unfold dxy dx dy pin
  rw [hf (update z i x) j y]
  dsimp only at hh
  rw [hh 1,hh 0]
  ring

theorem continuous_pin (hf : Continuous f) (i j : J) (x y : ℂ) :
    Continuous (pin i j x y f) := by
  apply hf.comp
  apply continuous_pi
  intro k
  by_cases e : k=j
  · simp [e,continuous_const]
  by_cases g : k=i
  · subst k; simp [update_of_ne e,continuous_const]
  simp only [update_of_ne e,update_of_ne g]
  exact continuous_apply _

theorem continuous_elim (hf : Continuous f) (i j : J) :
    Continuous (elim i j f) :=
  ((continuous_pin hf i j 1 0).sub (continuous_pin hf i j 0 0)).add
    ((continuous_pin hf i j 0 1).sub (continuous_pin hf i j 0 0))

theorem elim_stable [Fintype J] (hf : linearVar f) (hs : Stable f) (i j : J) :
    Stable (elim i j f) ∨ ∀ z, elim i j f z = 0 := by
  have hd : linearVar (dxy i j f) := ((hf.pin i j 1 1).sub (hf.pin i j 1 0)).sub
    ((hf.pin i j 0 1).sub (hf.pin i j 0 0))
  apply derivative_stable (hf.pin i j 0 0) (hf.elim i j) hd
  intro z hz x hx
  have h : pin i j x x f z ≠ 0 := hs _ (plane_upd (plane_upd hz i hx) j hx)
  rw [pin_formula hf] at h
  convert h using 1
  unfold elim
  ring

theorem rayleigh (hf : linearVar f) (hc : Continuous f) (hs : Stable f)
    (i j : J) (z : J → ℝ) {a b c d : ℝ}
    (ha : pin i j 0 0 f (fun i => z i) = a)
    (hb : dx i j f (fun i => z i) = b)
    (hh : dy i j f (fun i => z i) = c)
    (hd : dxy i j f (fun i => z i) = d) :
    a*d ≤ b*c := by
  by_contra! he
  let u : J → ℂ := fun i => z i
  let g := fun w => pin i j I 0 f w
  let l := fun w => pin i j I 1 f w - pin i j I 0 f w
  have hg : g u = a + b*I := by
    unfold g u; rw [pin_formula hf,ha,hb]; ring
  have hl : l u = c + d*I := by
    unfold l u; rw [pin_formula hf i j _ I 1,pin_formula hf i j _ I 0,hh,hd]; ring
  have hn : l u ≠ 0 := by
    rw [hl]
    intro hz
    have h₁ := congrArg Complex.re hz
    have h₂ := congrArg Complex.im hz
    simp at h₁ h₂
    simp [h₁,h₂] at he
  have hy : 0 < (-g u / l u).im := by
    rw [div_im,← sub_div]
    apply div_pos _ (normSq_pos.mpr hn)
    rw [hg,hl]
    simp; linarith
  let path := fun (t : ℝ) k => u k + t * I
  have hp : Tendsto path (𝓝[>] (0:ℝ)) (𝓝 u) := by
    have h : Continuous path := by unfold path; fun_prop
    have h0 : path 0 = u := by ext; simp [path]
    exact h0 ▸ (h.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have gl : Continuous l := (continuous_pin hc i j I 1).sub (continuous_pin hc i j I 0)
  have gg : Continuous g := continuous_pin hc i j I 0
  have ht := gl.continuousAt.tendsto.comp hp
  have ht' := (gg.continuousAt.tendsto.comp hp).neg.div ht hn
  have ht₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp',hn'⟩ := (ht₀.and ((plane_eventually ht' hy).and (ht.eventually_ne hn))).exists
  have hpl : plane (path t) := by intro k; simpa [path,u]
  let y := -g (path t) / l (path t)
  have h : pin i j I y f (path t) ≠ 0 :=
    hs _ (plane_upd (plane_upd hpl i (by simp)) j hp')
  apply h
  unfold pin
  rw [hf _ j y]
  change g (path t) + l (path t)*(-g (path t) / l (path t)) = 0
  rw [mul_div_cancel₀ _ (show l (path t) ≠ 0 from hn'),add_neg_cancel]
