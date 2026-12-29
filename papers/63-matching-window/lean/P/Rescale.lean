module
public import P.Trim

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {p H : ℝ} {n m j : ℕ} {D E : Data}

def shrunk (H : ℝ) (w : Fin n → ℝ) := fun i => w i/H

theorem shrunk_total (H : ℝ) (w : Fin n → ℝ) : total (shrunk H w) = total w/H := by
  simp only [total,shrunk,← sum_div]
theorem shrunk_sq (H : ℝ) (w : Fin n → ℝ) : sqWt (shrunk H w) = sqWt w/H^2 := by
  simp only [sqWt,shrunk,div_pow,← sum_div]
theorem shrunk_mom (H : ℝ) (w : Fin n → ℝ) : mom (shrunk H w) 4 = H^4*mom w 4 := by
  simp only [mom,shrunk,div_div_eq_mul_div,one_mul,div_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem scaled_admit {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (E : Data) (r : Ready E) (hp : 0 < H)
    (t : E.temp ≤ p*H) (m : ℕ) : Admits E (shrunk H w) (bareLaw d m) := by
  let U : Data := {E with l := E.l/H}
  have y : U.temp = E.temp/H := by simp only [U,temp];ring
  have q : 0 < U.temp := by rw [y];exact div_pos (temp_pos r) hp
  have u : U.temp ≤ p := by rw [y,div_le_iff₀ hp];exact t
  intro k i
  have b : E.edge (shrunk H w i) = U.edge (w i) := by rw [edge,edge,y,shrunk];ring_nf
  rw [b]
  exact (h i).cap U q u

structure Rescale (D E : Data) (p : ℝ) : Prop where
  top : Plateau D
  ready : Ready E
  size_eq : E.N = D.N/cutoff D
  lower : D.l/2 ≤ E.l/cutoff D
  upper : E.l/cutoff D ≤ D.l
  temp : E.temp ≤ p*cutoff D

namespace Rescale
variable {w : Fin n → ℝ} {v : Fin j → ℝ}

theorem fits (r : Rescale D E p) (u : total w ≤ D.N) (h : Trim (cutoff D) w v) :
    Fits E (shrunk (cutoff D) v) := by
  constructor
  · intro i
    rw [shrunk,le_div_iff₀ r.top.hp,one_mul]
    exact h.big i
  rw [shrunk_total,r.size_eq]
  exact div_le_div_of_nonneg_right (h.total.trans u) r.top.hp.le

theorem energy (r : Rescale D E p) (h : Trim (cutoff D) w v) :
    E.squareFee (shrunk (cutoff D) v) ≤ Stage.energy D w := by
  have a := r.top.hp
  have b := r.top.r.Np
  have c := r.top.r.lp
  have d := r.ready.lp
  rw [Stage.energy,squareFee,squareFee,r.size_eq,shrunk_sq]
  have t : D.l*cutoff D ≤ 2*E.l := by
    have l := r.lower
    rw [le_div_iff₀ a] at l
    linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left t
    (show 0 ≤ sqWt v from sum_nonneg fun _ _ => sq_nonneg _),mul_le_mul_of_nonneg_right h.sq d.le]

theorem mass (r : Rescale D E p) (u : total w ≤ D.N) (h : Trim (cutoff D) w v) :
    E.massFee (shrunk (cutoff D) v) ≤ D.massFee w + D.l*cutoff D*lightCount (cutoff D) w := by
  rw [massFee,massFee,r.size_eq,shrunk_total,← sub_div,← mul_div_assoc,← div_mul_eq_mul_div]
  have t := mul_le_mul_of_nonneg_right r.upper (sub_nonneg.mpr (h.total.trans u))
  linarith only [t,mul_le_mul_of_nonneg_left h.lost r.top.r.lp.le]
