module
public import E.Charge

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {x l f u c r t : ℝ} {w : Fin n → ℝ} {b : Dist (Fin n)}

theorem double_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    (prr : 1/2 ≤ r) (rr : r ≤ 1) (pt : 0 ≤ t)
    (S : Finset (Fin n)) (hs : l*S.card ≤ 1)
    (g : avg (fourier _) (doubleTerm l (fine x) (feat A) S) ≤
      r*coll (flat _) (feat A)+t) : charge p A f u b r t := by
  apply regular_charge a p h A ha prr rr pt
  have e := probe_fine a p h (feat A) 0 S hs
  simp only [lin_out,out_bad] at e
  linarith only [e,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr a.cap),mul_nonneg a.pos pt]

theorem linear_charge (odd : (2:F) ≠ 0) (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    (d : m+(k+1)=n) (prr : 1/2 ≤ r) (rr : r ≤ 1) (pt : 0 ≤ t)
    {v : ℝ} (hu : 2*l*(k+1:ℝ) ≤ v) (us : v ≤ 1)
    (rate : 1-(1-v)*(l*(1-fine x))*((k+1:ℝ)-2*√(k+1:ℝ)) ≤ r) :
    charge p A f u b r t := by
  obtain ⟨S,j,hs,hj⟩ := pivot_index odd ha d
  have f0 := fine_pos (show 0 < x by linarith [a.thick])
  have sizeS : (S.card:ℝ) = (k+1:ℝ) := by simp [hs]
  have sp : 0 < (k+1:ℝ) := by positivity
  apply double_charge a p h A ha prr rr pt S (by rw [sizeS];linarith)
  have z := double_estimate (feat A) S j hj (sqrt_pos.mpr sp)
    ((sq_sqrt sp.le).trans sizeS.symm) a.lp f0.le
    (show fine x ≤ 1 by linarith [fine_max a.thick]) (sizeS.symm ▸ hu : 2*l*S.card ≤ v) us
  rw [sizeS] at z
  exact z.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right rate
    ((one_div_pos.mpr (size_pos _)).le.trans (coll_floor _))) pt)

theorem medium_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    (d : m+(k+1)=n) (prr : 1/2 ≤ r) (rr : r ≤ 1)
    {v : ℝ} (hv : 0 < v) (uv : v < 1) (hs : l*(k+1:ℝ) ≤ 1)
    (rate : exp (-(l*(1-fine x)*(1-v))*(k+1:ℝ)) ≤ r)
    (tail : exp (-(v^2/8)*(k+1:ℝ)) ≤ t) : charge p A f u b r t := by
  obtain ⟨S,j,hj⟩ := pivot_sep ha d
  have sizeS : (S.card:ℝ) = (k+1:ℝ) := by simp [j]
  apply double_charge a p h A ha prr rr ((exp_pos _).le.trans tail) S (by rwa [sizeS])
  have g := precise_mean _ S hj hv uv a.lp (show fine x < 1 by linarith [fine_max a.thick])
  rw [sizeS] at g
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_right rate
    ((one_div_pos.mpr (size_pos _)).le.trans (coll_floor _))) tail)

theorem many_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    {v : ℝ} (hv : 0 < v) (S : Finset (Fin n)) (hs : Separate F (feat A) S)
    (ad : ∀ i ∈ S, v ≤ l*w i)
    (rate : exp (-(v*(1-10/x)^2)*S.card) ≤ r)
    (tail : exp (-((10/x)^2/8)*S.card) ≤ t) : charge p A f u b r t := by
  have e := probe_cost a p h (feat A) 0 S hv.le ad
  simp only [lin_out,out_bad] at e
  have xp : 0 < x := by linarith [a.thick]
  have g := large_mean (feat A) (extra A) (fun _ _ _ j eq => ⟨j,eq⟩) S hs
    (show 0 < 10/x by positivity) (by rw [div_le_iff₀ xp];linarith [a.thick]) hv
  have lo := coll_floor (feat A)
  have sn : size (Fin n) = n := by simp [size]
  rw [sn] at g lo
  have z := g.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right rate
    (sub_nonneg.mpr lo)) le_rfl) tail)
  have q : 0 ≤ triples (extra A) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have fp := a.pos
  have pt := (exp_pos _).le.trans tail
  rw [charge,no ha,mul_zero,_root_.add_zero]
  linarith only [e,mul_le_mul_of_nonneg_left z (sub_nonneg.mpr a.cap),
    show 0 ≤ f*(16/(n:ℝ)^4 * triples (extra A)+t) by positivity]
