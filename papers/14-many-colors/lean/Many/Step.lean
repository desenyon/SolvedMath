import Many.Profile

/-! The change in the bound when one color class is removed. -/
noncomputable section
namespace Many
open Real Finset Stars

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {k : ℕ}
variable (G : Host V E) (S : Finset E)

def missing (k : ℕ) (U : Finset E) : Config V k :=
  fun i => ⟨k-(G.inc U i).card,by omega⟩
def total (k : ℕ) (r : ℝ) := ∑ i, slack G S k r i
def charge (k : ℕ) (r a : ℝ) := Fintype.card V * base k r - total G S k r/(2*r) +
  -a * total G S k r
def activity (r a : ℝ) := a-log r/2

omit [Fintype V] [DecidableEq E] in
lemma missing_spec (U : Finset E) (few : ∀ i, (G.inc U i).card ≤ k) (i : V) :
    (G.inc U i).card = need (missing G k U) i := by
  simp [need,missing,Nat.sub_sub_self (few i)]

lemma removed (U : Finset E) (h : U ⊆ S) (few : ∀ i, (G.inc U i).card ≤ k) (r : ℝ) :
    total G (S \ U) k (r-1) = total G S k r - ∑ i, z (missing G k U) i := by
  unfold total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have q : G.inc (S \ U) i = G.inc S i \ G.inc U i := by
    ext e;simp only [Host.inc,mem_sdiff,mem_filter];tauto
  unfold slack
  rw [q,card_sdiff_of_subset (G.sub_inc h i),Nat.cast_sub (card_le_card (G.sub_inc h i)),
    missing_spec G U few i,need_eq]
  ring

omit [DecidableEq E] in
lemma changed (x : Config V k) {r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (cap : ∀ i, ((G.inc S i).card:ℝ) ≤ k*r) (a : ℝ) :
    cost (G.nb S) (need x) + -a * (total G S k r - ∑ i, z x i) ≤
      charge G S k r a + energy G (scale k r) (activity r a) (field G S k r) S x := by
  have y (i : V) : z x i * (activity r a + field G S k r i) =
      z x i * (-log r/2 + field G S k r i) + a*z x i := by unfold activity;ring
  have t := profile G S x hk hr cap
  unfold energy at t
  unfold charge total energy
  simp_rw [y]
  rw [sum_add_distrib,← mul_sum]
  linarith only [t]

lemma collect (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (cap : ∀ i, ((G.inc S i).card:ℝ) ≤ k*r) (a : ℝ)
    (Y : Finset (Finset E)) (inside : ∀ U ∈ Y, U ⊆ S)
    (few : ∀ U ∈ Y, ∀ i, (G.inc U i).card ≤ k) :
    ∑ U ∈ Y, exp (-a * total G (S \ U) k (r-1)) ≤
      exp (charge G S k r a) * Z G (scale k r) (activity r a) (field G S k r) k S := by
  classical
  rw [← sum_fiberwise Y (missing G k),Z,mul_sum]
  refine sum_le_sum fun x _ => ?_
  let F := Y.filter (fun U => missing G k U = x)
  have t (U) (hU : U ∈ F) : total G (S \ U) k (r-1) = total G S k r - ∑ i, z x i := by
    obtain ⟨m,e⟩ := mem_filter.mp hU
    rw [removed G S U (inside U m) (few U m),e]
  have d (U) (hU : U ∈ F) (i : V) : (G.inc U i).card = need x i := by
    obtain ⟨m,e⟩ := mem_filter.mp hU
    rw [missing_spec G U (few U m),e]
  have b := factors G S (need x) F (fun U h => inside U (mem_filter.mp h).1) d
  rw [sum_congr (s₂:=F) rfl (g:=fun _ => exp (-a * (total G S k r - ∑ i, z x i)))
      (fun U h => by rw [t U h]),sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans ?_
  rw [weight,← exp_add,← exp_add,exp_le_exp]
  exact changed G S x hk hr cap a

lemma err_mono {w v : ℝ} (hw : 0 ≤ w) (h : w ≤ v) : err k w ≤ err k v := by
  unfold err tailCost
  exact add_le_add h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 2) (by positivity))

lemma step (hk : 0 < k) {r : ℝ} (hr : 1 ≤ r)
    (cap : ∀ i, ((G.inc S i).card:ℝ) ≤ k*r) {a b w : ℝ}
    (hl : activity r a ≤ 0) (hw : exp (activity r a) ≤ w)
    (small : (R k * w)^2 ≤ 1/2)
    (advance : b - a ≤ (1/2 - exp 1*w)/r)
    (Y : Finset (Finset E)) (inside : ∀ U ∈ Y, U ⊆ S)
    (few : ∀ U ∈ Y, ∀ i, (G.inc U i).card ≤ k) :
    ∑ U ∈ Y, exp (-a * total G (S \ U) k (r-1)) ≤
      exp (Fintype.card V * (base k r + err k w) - b * total G S k r) := by
  have rp : 0 < r := by linarith
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp' : 0 < (k:ℝ) := by positivity
  have g : k*r ≤ scale k r := by
    unfold scale
    rw [sq,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) kp
  have hK : 1 ≤ scale k r := (one_le_mul_of_one_le_of_one_le kp hr).trans g
  have pos (i : V) : 0 ≤ slack G S k r i := sub_nonneg.mpr (cap i)
  have hu (i : V) : field G S k r i ≤ 1 :=
    (div_le_one (by positivity : 0 < k*r)).mpr (sub_le_self _ (Nat.cast_nonneg _))
  have hp (i : V) : 0 ≤ field G S k r i := div_nonneg (pos i) (by positivity)
  have bound (i : V) : ((G.inc S i).card:ℝ)*k ≤ scale k r :=
    (mul_le_mul_of_nonneg_right (cap i) kp'.le).trans_eq (by unfold scale;ring)
  have size : 2*(S.card:ℝ) ≤ Fintype.card V*scale k r := by
    have z := sum_le_sum (s:=univ) (fun i _ => (cap i).trans g)
    rwa [← Nat.cast_sum,Four.hand,Nat.cast_mul,Nat.cast_ofNat,sum_const,card_univ,nsmul_eq_mul] at z
  have ra : 0 ≤ R k := by unfold R;positivity
  have small' := (pow_le_pow_left₀ (mul_nonneg ra (exp_pos _).le)
    (mul_le_mul_of_nonneg_left hw ra) 2).trans small
  refine (collect G S hk rp cap a Y inside few).trans
    ((mul_le_mul_of_nonneg_left
      (partition G _ _ _ S hK hl hu hp small' bound size) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  have v := mul_le_mul_of_nonneg_left (err_mono (k:=k) (exp_pos _).le hw)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have tn : 0 ≤ total G S k r := sum_nonneg (fun i _ => pos i)
  have u : ∑ i, field G S k r i ≤ total G S k r / r := by
    unfold field
    rw [← sum_div]
    exact div_le_div_of_nonneg_left tn rp (le_mul_of_one_le_left rp.le kp)
  have e := mul_le_mul (mul_le_mul_of_nonneg_left hw (exp_pos 1).le) u
    (sum_nonneg (fun i _ => hp i)) (mul_nonneg (exp_pos _).le ((exp_pos _).le.trans hw))
  have t := mul_le_mul_of_nonneg_right advance tn
  unfold charge
  simp only [div_eq_mul_inv,mul_inv_rev] at e t ⊢
  linarith only [e,t,v]
end Many
