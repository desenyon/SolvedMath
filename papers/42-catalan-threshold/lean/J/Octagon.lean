module
public import J.Plane
public import J.Logs

@[expose] public section
noncomputable section
namespace Web
open Real Finset

def s : ℝ := 1/1875
def a : ℝ := 1-1/10^13
def gain := s*a/4 + 3*(s*a)^2/32
def tax := s^2/(8*(1-s^2))
def cost := s+s^2/(2*(1-s))

def ray : Fin 4 → V :=
  ![(1,0),(0,1),(√2/2,√2/2),(√2/2,-√2/2)]
def arm (i : Fin 4) := scale (√s) (ray i)

theorem ray_unit (i : Fin 4) : dot (ray i) (ray i) = 1 := by
  have he := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  fin_cases i <;> norm_num [dot,ray] <;> nlinarith

theorem arm_norm (i : Fin 4) : dot (arm i) (arm i) = s :=
  ds_self (ray_unit i) (by norm_num [s])

theorem arm_moments (x : V) :
    (∑ i, dot x (arm i)^2) = 2*s*dot x x ∧
    (∑ i, dot x (arm i)^4) = 3/2*s^2*(dot x x)^2 := by
  have h (i : Fin 4) : dot x (arm i)^2 = s * dot x (ray i)^2 := by
    rw [show dot x (arm i) = √s * dot x (ray i) by unfold arm scale dot; dsimp; ring,
      mul_pow,sq_sqrt (by norm_num [s])]
  have hh (i : Fin 4) : dot x (arm i)^4 = s^2 * (dot x (ray i)^2)^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,h,mul_pow]
  have hm : dot x (ray 2)^2 = (x.1+x.2)^2/2 := by
    rw [show dot x (ray 2) = (x.1+x.2)*√2/2 by norm_num [dot,ray];ring,
      div_pow,mul_pow,sq_sqrt (by norm_num)]
    ring
  have hn : dot x (ray 3)^2 = (x.1-x.2)^2/2 := by
    rw [show dot x (ray 3) = (x.1-x.2)*√2/2 by norm_num [dot,ray];ring,
      div_pow,mul_pow,sq_sqrt (by norm_num)]
    ring
  simp_rw [h,hh]
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  simp only [hm,hn]
  norm_num [ray,dot]
  constructor <;> ring

abbrev Cluster (m : ℕ) := Option (Fin m × Fin 4 × Bool)
def bead {m : ℕ} : Cluster m → V
  | none => (0,0)
  | some (_,i,false) => arm i
  | some (_,i,true) => -(arm i)

theorem bead_norm {m : ℕ} (b : Cluster m) : dot (bead b) (bead b) < 1 := by
  rcases b with _|⟨_,i,_|_⟩
  · norm_num [bead,dot]
  · rw [bead,arm_norm]; norm_num [s]
  · rw [bead,show dot (-(arm i)) (-(arm i)) = dot (arm i) (arm i) by simp [dot],arm_norm]
    norm_num [s]

theorem logrow (m : ℕ) (x : V) (h : dot x x ≤ 1) :
    (∑ b : Cluster m, log (1-dot x (bead b))) =
      (m:ℝ) * ∑ i, log (1-dot x (arm i)^2) := by
  have he (i : Fin 4) : dot x (arm i)^2 < 1 := by
    have e := dot_le x (arm i)
    rw [arm_norm,s] at e
    linarith
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have h0 : dot x (bead (none : Cluster m)) = 0 := by simp [bead,dot]
  rw [h0,sub_zero,log_one,zero_add]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,bead]
  have hf (i : Fin 4) : log (1-dot x (-arm i)) + log (1-dot x (arm i)) =
      log (1-dot x (arm i)^2) := by
    rw [show dot x (-arm i) = -dot x (arm i) by simp [dot];ring,sub_neg_eq_add,
      add_comm,pairlog (he i)]
  simp_rw [hf]
  simp

theorem cross_row (m : ℕ) {x : V} (h : dot x x = a) :
    (∑ b : Cluster m, log (1-dot x (bead b))) ≤ -(8*m:ℝ) * gain := by
  rw [logrow m x (by rw [h]; norm_num [a])]
  have hu : (∑ i, log (1-dot x (arm i)^2)) ≤
      ∑ i, (-dot x (arm i)^2 - dot x (arm i)^4/2) := by
    apply sum_le_sum
    intro i _
    have e := dot_le x (arm i)
    rw [arm_norm,h,a,s] at e
    rw [show (4:ℕ)=2*2 by rfl,pow_mul]
    exact log_hi (sq_nonneg _) (by linarith)
  rw [sum_sub_distrib,sum_neg_distrib,←sum_div,(arm_moments x).1,(arm_moments x).2,h] at hu
  apply le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m))
  unfold gain
  exact le_of_eq (by ring)

theorem bead_row (m : ℕ) {x : V} (h : dot x x = s) :
    -(8*m:ℝ) * (2*tax) ≤ ∑ b : Cluster m, log (1-dot x (bead b)) := by
  rw [logrow m x (by rw [h]; norm_num [s])]
  have hl : (∑ i, -dot x (arm i)^2/(1-s^2)) ≤
      ∑ i, log (1-dot x (arm i)^2) := by
    apply sum_le_sum
    intro i _
    have e := dot_le x (arm i)
    rw [arm_norm,h,←sq] at e
    exact log_rate (sq_nonneg _) e (by norm_num [s])
  rw [←sum_div,sum_neg_distrib,(arm_moments x).1,h] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m))
  exact le_of_eq (by norm_num [tax,s];ring)

theorem cluster_bound (m : ℕ) (l : V → ℝ) (t : ℝ) (h0 : l (0,0) = 0)
    (h : ∀ x, dot x x = s → t ≤ l x) :
    8*(m:ℝ)*t ≤ ∑ b : Cluster m, l (bead b) := by
  rw [Fintype.sum_option,bead,h0,zero_add]
  have he : 8*(m:ℝ)*t = ∑ _u : Fin m × Fin 4 × Bool, t := by simp; left; ring
  rw [he]
  apply sum_le_sum
  rintro ⟨_,i,_|_⟩ _
  · exact h _ (arm_norm i)
  · apply h
    rw [bead,show dot (-arm i) (-arm i) = dot (arm i) (arm i) by simp [dot],arm_norm]

theorem clique (m : ℕ) :
    -(8*(m:ℝ))^2 * (2*tax) ≤ ∑ b : Cluster m, ∑ d : Cluster m,
      log (1-dot (bead b) (bead d)) := by
  rw [show -(8*(m:ℝ))^2*(2*tax) = 8*(m:ℝ)*(-(8*(m:ℝ))*(2*tax)) by ring]
  exact cluster_bound m (fun x => ∑ d : Cluster m, log (1-dot x (bead d))) _
    (by simp [dot]) (fun _ h => bead_row m h)

theorem loops (m : ℕ) : 8*(m:ℝ)*(-cost) ≤
    ∑ b : Cluster m, log (1-dot (bead b) (bead b)) := by
  apply cluster_bound m (fun x => log (1-dot x x)) _ (by simp [dot])
  intro x hx
  rw [hx,cost,neg_add']
  linarith [log_lo (by norm_num [s] : 0 ≤ s) (by norm_num [s] : s < 1)]
