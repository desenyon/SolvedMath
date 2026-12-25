import Many.Partition

/-! Summing the tangent penalties over both ends of each edge. -/
noncomputable section
namespace Many
open Real Stars Finset
open scoped Nat
variable {V E : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (G : Host V E) (S : Finset E)

def scale (k : ℕ) (r : ℝ) := (k:ℝ)^2*r
def slack (k : ℕ) (r : ℝ) (i : V) := (k:ℝ)*r - (G.inc S i).card
def field (k : ℕ) (r : ℝ) (i : V) := slack G S k r i / (k*r)
def base (k : ℕ) (r : ℝ) :=
  (k:ℝ)/2 * (log (scale k r)-1 + (3+3*log (scale k r+1))/scale k r) - log (k !:ℝ)
def need (x : Config V k) (i : V) : ℕ := k - (x i).val
def around (x : Config V k) (i : V) := ∑ j ∈ G.nb S i, z x j

omit [Fintype V] [DecidableEq V] in
lemma need_eq (x : Config V k) (i : V) : (need x i:ℝ) = k - z x i :=
  Nat.cast_sub (Nat.le_of_lt_succ (x i).isLt)

omit [Fintype V] [DecidableEq V] in
lemma saved (hk : 0 < k) (x : Config V k) (i : V) :
    log (k !:ℝ) ≤ log ((need x i)!:ℝ) + z x i * log k := by
  have a : k ! ≤ (need x i)! * k^(x i).val :=
    (Nat.factorial_mul_descFactorial (Nat.le_of_lt_succ (x i).isLt)).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  have b := log_le_log (by positivity : 0 < (k !:ℝ))
    (show (k !:ℝ) ≤ ((need x i)!:ℝ) * (k:ℝ)^(x i).val by exact_mod_cast a)
  rwa [log_mul (by positivity) (by positivity),log_pow] at b

omit [Fintype V] in
lemma row (x : Config V k) (i : V) :
    (D (G.nb S) (need x) i : ℝ) = (G.inc S i).card * (k:ℝ) - around G S x i := by
  simp [D,need_eq,sum_sub_distrib,nbCard,around]

omit [Fintype V] in
lemma single (x : Config V k) {r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (i : V) (cap : ((G.inc S i).card:ℝ) ≤ k*r) :
    (need x i:ℝ) * f (D (G.nb S) (need x) i)/2 - log ((need x i)!:ℝ) ≤
    base k r - slack G S k r i / (2*r) + z x i * (-log r/2 + field G S k r i)
    + (z x i * (G.inc S i).card - around G S x i) / (2*k*r)
    + z x i * around G S x i / (2*scale k r) := by
  have kp : 0 < (k:ℝ) := by positivity
  have p : 0 < scale k r := by unfold scale;positivity
  have sz : (D (G.nb S) (need x) i : ℝ) ≤ scale k r := by
    rw [row,scale]
    have t : 0 ≤ around G S x i := sum_nonneg fun j _ => zpos x j
    nlinarith [mul_le_mul_of_nonneg_right cap kp.le]
  have t := mul_le_mul_of_nonneg_left (tangent p sz) (Nat.cast_nonneg (α:=ℝ) (need x i))
  have u := saved hk x i
  have e : 0 ≤ z x i * ((3+3*log (scale k r+1))/scale k r) := by
    have y := log_nonneg (show 1 ≤ scale k r+1 by linarith)
    exact mul_nonneg (zpos x i) (by positivity)
  have h : log (scale k r) = 2*log k + log r := by
    rw [scale,log_mul (by positivity) hr.ne',log_pow];norm_num
  rw [row,need_eq,h] at t
  rw [base,h,need_eq,field,slack]
  have id : ((k:ℝ) - z x i) *
      (scale k r - ((G.inc S i).card * (k:ℝ) - around G S x i)) / scale k r =
      ((k:ℝ)*r - (G.inc S i).card)/r + z x i -
      2*z x i*(((k:ℝ)*r - (G.inc S i).card)/(k*r)) -
      (z x i * (G.inc S i).card - around G S x i)/(k*r) -
      z x i*around G S x i/scale k r := by
    unfold scale
    field_simp
    ring
  simp only [div_eq_mul_inv, mul_inv_rev] at t id e ⊢
  linarith only [t,u,e,id]

lemma balanced (x : Config V k) :
    ∑ i, (z x i * (G.inc S i).card - around G S x i) = 0 := by
  have q := flipSum (G.nb S) (G.neigh_symm S) (fun _ j => z x j)
  simp only [sum_const,nbCard,nsmul_eq_mul] at q
  rw [sum_sub_distrib,sub_eq_zero]
  simpa only [around,mul_comm] using q.symm

lemma bonds (x : Config V k) (K : ℝ) :
    ∑ i, z x i * around G S x i / (2*K) = ∑ e ∈ S, bond G K x e := by
  let h (i : V) (e : E) := z x i * z x (G.other i e) / (2*K)
  have a : (∑ i, ∑ e ∈ G.inc S i, h i e) =
      ∑ e ∈ S, (h (G.a e) e + h (G.b e) e) := by
    have t := G.incidence S (fun i e => exp (h i e))
    simp only [← exp_sum,← exp_add] at t
    exact exp_injective t
  have b (i : V) : z x i * around G S x i / (2*K) = ∑ e ∈ G.inc S i, h i e := by
    unfold around Host.nb
    rw [sum_image (neighborhood G S i),mul_sum,sum_div]
  simp_rw [b]
  rw [a]
  refine sum_congr rfl fun e _ => ?_
  simp only [h,Host.other,ite_true,ite_eq_right (G.loopless e).symm,bond]
  ring

lemma profile (x : Config V k) {r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (cap : ∀ i, ((G.inc S i).card:ℝ) ≤ k*r) :
    cost (G.nb S) (need x) ≤
    Fintype.card V * base k r - (∑ i, slack G S k r i)/(2*r)
      + energy G (scale k r) (-log r/2) (field G S k r) S x := by
  refine (sum_le_sum (s:=univ) (fun i _ => single G S x hk hr i (cap i))).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← sum_div,← sum_div,balanced,zero_div,add_zero,bonds,energy,add_assoc]
end Many
