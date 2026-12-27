module
public import M.Curve
@[expose] public section
noncomputable section
namespace Spectral
open Real

set_option maxHeartbeats 1300000

def Price (B V A Q : ℝ) : Prop :=
  V ≤ B*(1-A) ∧ -log (1-V)-V ≤ B^2*Q

theorem pay {y k B V A Q : ℝ} (_by0 : 0 ≤ B)
    (hv : 0 ≤ V) (hy : V ≤ y) (hu : y < 1)
    (rv : V ≤ B*(1-A)) (hk : 0 ≤ k)
    (hy' : -log (1-y)-y ≤ y^2*k) (hQ : (1-A)^2*k ≤ Q) :
    Price B V A Q := by
  have hh := margin_nonneg (a:=k) (d:=0) (l:=0) (r:=y) le_rfl hu le_rfl
    (by linarith) (by simp [margin]) (by unfold margin; linarith) hv hy
  refine ⟨rv,?_⟩
  calc
    _ ≤ V^2*k := by unfold margin at hh; linarith
    _ ≤ (B*(1-A))^2*k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv rv 2) hk
    _ ≤ B^2*Q := by rw [mul_pow,mul_assoc]; gcongr

theorem priced {m H p L q B V A Q a d l r : ℝ}
    (hm : 0 ≤ m) (hp : 2*m ≤ p) (hpq : p ≤ q)
    (hL : 0 < L) (hle : L ≤ H) (hb : 0 ≤ B)
    (hv : 0 ≤ V) (eb : 2*L*B = 2*L-m*q) (ev : 4*L*V = 4*L-q^2)
    (ha : 0 ≤ A) (_hA : A ≤ 1)
    (_hl : 0 ≤ l) (hr : r < 1)
    (pos : ∀ y ∈ Set.Icc l r, 0 ≤ a+d*y)
    (cur : ∀ y ∈ Set.Icc l r, -log (1-y)-y ≤ y^2*(a+d*y))
    (e0 : 0 ≤ 4*H*(1-l)-p^2)
    (e1 : 0 ≤ p^2-4*H*(1-r))
    (e2 : 0 ≤ (4*H-2*m*p)*(1-A)-(4*H-p^2))
    (e3 : 0 ≤ 4*H*Q-(1-A)^2*(4*H*a+d*(4*H-p^2))) :
    Price B V A Q := by
  have H0 := hL.trans_le hle
  let y := (4*H-p^2)/(4*H)
  have ey : 4*H*y = 4*H-p^2 := mul_div_cancel₀ _ (by positivity)
  have yl : l ≤ y := by apply le_of_mul_le_mul_left _ (show 0 < 4*H by positivity); linarith
  have yr : y ≤ r := by apply le_of_mul_le_mul_left _ (show 0 < 4*H by positivity); linarith
  have vy : V ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ p) hpq 2]
  have rv : V ≤ B*(1-A) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    linarith only [congrArg (fun z : ℝ => 2*z*(1-A)) eb,ev,e2,
      mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ p+q-2*m*(1-A) by nlinarith),
      mul_nonneg (sub_nonneg.mpr hle) ha]
  apply pay hb hv vy (yr.trans_lt hr) rv (pos y ⟨yl,yr⟩) (cur y ⟨yl,yr⟩)
  apply le_of_mul_le_mul_left _ (show 0 < 4*H by positivity)
  linarith only [e3,congrArg (fun z : ℝ => d*(1-A)^2*z) ey]

theorem price_small {m L q B V : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1/3)
    (hpq : P (b (m*m)) m ≤ q) (hL : 0 < L) (hle : L ≤ h m (m*m))
    (hb : 0 ≤ B) (hv : 0 ≤ V) (eb : 2*L*B = 2*L-m*q) (ev : 4*L*V = 4*L-q^2) :
    Price B V (alpha m) (delta m) := by
  obtain ⟨a,b',d,e⟩ := curve0 m hm hu
  refine priced (a:=913/1000-215/100*(169/270)) (d:=215/100)
    (l:=169/270) (r:=49/60) hm ?_ hpq hL hle hb hv eb ev
    (by unfold alpha; linarith) (by unfold alpha; linarith)
    (by norm_num) (by norm_num) ?_ ?_ a b' d ?_
  · unfold P b c
    nlinarith
  · intro y hy
    linarith [hy.1]
  · intro y hy
    have hh := k2_bound hy.1 hy.2
    unfold k2 at hh
    linarith
  · linarith only [e]

theorem price_middle {m L q B V : ℝ} (hl : 1/3 ≤ m) (hu : m ≤ 1/2)
    (t : ℝ) (et : t = 2*m^2 + (1-2*m)^2)
    (hpq : P (b (m*t)) m ≤ q) (hL : 0 < L) (hle : L ≤ h t (m*t))
    (hb : 0 ≤ B) (hv : 0 ≤ V) (eb : 2*L*B = 2*L-m*q) (ev : 4*L*V = 4*L-q^2) :
    Price B V (alpha m) (403/500) := by
  subst t
  obtain ⟨a,b',d,e⟩ := curve1 m hl hu
  refine priced (a:=217/1000) (d:=1112/1000)
    (l:=1/2) (r:=169/270) (by linarith) ?_ hpq hL hle hb hv eb ev
    (by unfold alpha; linarith) (by unfold alpha; linarith)
    (by norm_num) (by norm_num) ?_ ?_ a b' d ?_
  · unfold P b c
    nlinarith [mul_nonneg (show 0 ≤ 1-2*m by linarith)
        (show 0 ≤ 3*m^2-2*m+1 by nlinarith [sq_nonneg (m-1/3)])]
  · intro y hy
    linarith [hy.1]
  · intro y hy
    have hh := k1_bound hy.1 hy.2
    unfold k1 at hh
    linarith
  · linarith only [e]

theorem price_large {m L q B V : ℝ} (hl : 1/2 ≤ m) (hpq : 2*m ≤ q)
    (hL : 0 < L) (hle : L ≤ m^2+(1-m)^2)
    (hb : 0 ≤ B) (hv : 0 ≤ V) (eb : 2*L*B = 2*L-m*q) (ev : 4*L*V = 4*L-q^2) :
    Price B V 0 (403/500) := by
  have vy : V ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*m) hpq 2]
  have rv : V ≤ B*(1-0) := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    nlinarith
  apply pay hb hv vy (by norm_num) rv (show (0:ℝ) ≤ 773/1000 by norm_num)
  · linarith [log_half.1,show log ((1:ℝ)-1/2) = log ((1:ℝ)/2) by norm_num]
  · norm_num
end Spectral
