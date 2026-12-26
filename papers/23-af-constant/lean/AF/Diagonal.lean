module
public import AF.Stable

@[expose] public section
noncomputable section
namespace AF
open Complex Filter Function Topology Finset
variable {J : Type} [DecidableEq J] {a b d : (J → ℂ) → ℂ}

theorem linearVar.add (ha : linearVar a) (hb : linearVar b) :
    linearVar (fun z => a z + b z) := by
  intro z i x
  dsimp
  rw [ha z i x,hb z i x]; ring

theorem linearVar.sub (ha : linearVar a) (hb : linearVar b) :
    linearVar (fun z => a z - b z) := by
  intro z i x
  dsimp
  rw [ha z i x,hb z i x]; ring

theorem linearVar.right (ha : linearVar a) (c : ℂ) :
    linearVar (fun z => a z*c) := by
  intro z i x
  dsimp
  rw [ha z i x]; ring

theorem zero_limit [Fintype J] (g : ℝ → (J → ℂ) → ℂ)
    (hs : ∀ t > 0, Stable (g t)) (hl : ∀ t, linearVar (g t))
    (hc : ∀ z, Continuous (fun t => g t z)) (he : ∀ z, g 0 z = b z) :
    Stable b ∨ ∀ z, b z = 0 := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Stable (g t) ∧ linearVar (g t) :=
    Filter.Eventually.mono (p:=fun t => t ∈ Set.Ioi (0:ℝ)) self_mem_nhdsWithin fun t ht => ⟨hs t ht,hl t⟩
  have h : g 0 = b := funext he
  subst b
  exact stable_limit hh (fun z => (hc z).continuousAt.mono_left nhdsWithin_le_nhds) (hl _)

theorem square_exists (x : ℂ) : ∃ y, y^2 = x := by
  by_cases h : x=0
  · exact ⟨0,by simp [h]⟩
  refine ⟨exp (log x/2),?_⟩
  rw [pow_two,← exp_add,add_halves,exp_log h]

theorem no_vertex {a b d : ℂ} (hd : d ≠ 0)
    (h : ∀ x : ℂ, 0 < x.im → a + b*x + d*x^2 ≠ 0)
    (x : ℂ) (hx : 0 < x.im) : b + d*(2*x) ≠ 0 := by
  intro he
  have hb : b = -d*(2*x) := by linear_combination he
  subst b
  obtain ⟨y,hy⟩ := square_exists (x^2-a/d)
  have heq : y^2*d = x^2*d - a := by rw [hy,sub_mul,div_mul_cancel₀ _ hd]
  by_cases hp : 0 < (x+y).im
  · apply h _ hp
    linear_combination heq
  apply h (x-y) (by simp only [add_im,sub_im] at *; linarith)
  linear_combination heq

theorem derivative_stable [Fintype J] (ha : linearVar a) (hb : linearVar b)
    (hd : linearVar d)
    (h : ∀ z, plane z → ∀ x : ℂ, 0 < x.im → a z + b z*x + d z*x^2 ≠ 0) :
    Stable b ∨ ∀ z, b z = 0 := by
  have top : Stable d ∨ ∀ z, d z = 0 := by
    apply zero_limit (fun (t : ℝ) z => d z + b z * (-I*t) - a z*(t:ℂ)^2)
    · intro t ht z hz
      have hi := h z hz (I/t) (by simp [div_im]; positivity)
      intro he
      apply hi
      have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      field_simp
      rw [I_sq]
      linear_combination -he
    · exact fun t => (hd.add (hb.right _)).sub (ha.right _)
    · intro z; fun_prop
    · intro z; simp
  rcases top with hs|he
  · apply zero_limit (fun (t : ℝ) z => b z + d z*(2*(t*I)))
    · intro t ht z hz
      exact no_vertex (hs z hz) (h z hz) _ (by simpa)
    · exact fun t => hb.add (hd.right _)
    · intro z; fun_prop
    · intro z; simp
  apply zero_limit (fun (t : ℝ) z => b z - a z*(I*t))
  · intro t ht z hz
    have hi := h z hz (I/t) (by simp [div_im]; positivity)
    intro heq
    apply hi
    rw [he,zero_mul,add_zero]
    have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
    rw [sub_eq_zero.mp heq]
    linear_combination a z*t*I_sq
  · exact fun t => hb.sub (ha.right _)
  · intro z; fun_prop
  · intro z; simp
