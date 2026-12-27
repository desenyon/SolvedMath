module
public import L.Jump
public import L.Integral

@[expose] public section
noncomputable section
namespace Lag
open Complex Finset
variable {f g : ℂ → ℂ} {c d : ℝ}

theorem Jump.congr (h : Jump f c) (e : ∀ z, Upper z → g z = f z) :
    Jump g c := by
  obtain ⟨F,hF,hc⟩ := h
  exact ⟨F,fun z hz => by rw [e z hz]; exact hF z hz,hc⟩

theorem Jump.add (h : Jump f c) (k : Jump g d) :
    Jump (fun z => f z + g z) (c+d) := by
  obtain ⟨F,hF,hc⟩ := h
  obtain ⟨G,hG,hd⟩ := k
  refine ⟨F+G,fun z hz => ?_,fun x y hx hy => ?_⟩
  · rw [add_div]
    exact (hF z hz).add (hG z hz)
  · simp only [Pi.add_apply,add_im]
    linarith only [hc x y hx hy,hd x y hx hy]

theorem Jump.scale (h : Jump f c) (r : ℝ) :
    Jump (fun z => (r:ℂ) * f z) (r*c) := by
  obtain ⟨F,hF,hc⟩ := h
  refine ⟨fun z => r * F z,fun z hz => ?_,fun x y hx hy => ?_⟩
  · rw [mul_div_assoc]
    exact (hF z hz).const_mul (r:ℂ)
  · simp only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
    linear_combination r * hc x y hx hy

theorem jump_sum {ι : Type} (s : Finset ι) (a : ι → ℂ → ℂ) (b : ι → ℝ)
    (h : ∀ i, Jump (a i) (b i)) :
    Jump (fun z => ∑ i ∈ s, a i z) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ => 0,fun z _ => by simpa using hasDerivAt_const z (0:ℂ),by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem jump_pole (r : ℝ) (j : ℕ) :
    Jump (fun z => exp (r*z)/z^j) (r^j/fac j) := by
  induction j with
  | zero => simpa using jump_exp r
  | succ j ih =>
    obtain ⟨F,hF,hc⟩ := ih
    let H := fun z : ℂ => exp (r*z) / z^(j+1)
    refine ⟨fun z => ((r:ℂ)*F z - H z)/(j+1:ℂ),fun z hz => ?_,fun x y hx hy => ?_⟩
    · have hd := (((hasDerivAt_id' z).const_mul (r:ℂ)).cexp).div
        ((hasDerivAt_id' z).pow (j+1)) (pow_ne_zero _ hz.ne)
      convert ((((hF z hz).const_mul (r:ℂ)).sub hd).div_const (j+1:ℂ)) using 1
      simp only [Nat.cast_add,Nat.cast_one,Pi.pow_apply,Nat.add_sub_cancel,pow_succ]
      have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have := hz.ne
      field_simp
      ring
    · have he (t : ℝ) : H t = (↑(Real.exp (r*t)/t^(j+1)) : ℂ) := by
        unfold H;push_cast;rfl
      simp only [he,div_im,mul_im,sub_im,add_im,ofReal_re,ofReal_im,natCast_im,one_im,
        mul_zero,zero_mul,add_zero,sub_zero,zero_div,add_re,natCast_re,one_re]
      rw [fac_succ,←sub_div,←sub_mul,←mul_sub,hc x y hx hy]
      have hf := (fp j).ne'
      have hn : (j:ℝ)+1 ≠ 0 := by positivity
      rw [normSq_apply]
      simp
      field_simp
      ring
end Lag
