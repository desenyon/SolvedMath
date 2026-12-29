module
public import E.Induct

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {D : Data} {n : ℕ}

def error (a C R g : ℝ) :=
  exp (101+a*(C+log R-g)) + tollScale*(2/C) + exp (2-g) + 2*10^16/R

theorem initial_wall (r : Ready D) :
    D.wall D.N 1 = exp (101+D.a*(D.C+log D.R-D.g)) := by
  have p := r.Np
  have h : D.ratio D.N 1 = D.R*D.N := by unfold ratio;field_simp
  have u : 1 ≤ D.ratio D.N 1 := by
    rw [h]
    exact one_le_mul_of_one_le_of_one_le (by linarith [r.rp]) r.np
  rw [wall_early r u,height,bare,h,log_mul r.Rp.ne' p.ne',sqrt_one,div_one,r.eq,r.form]
  congr 1
  ring

theorem initial_stock (r : Ready D) (eq : D.N=(n:ℝ)) :
    D.stock (fun _ : Fin n => (1:ℝ)) = 1/D.L + 2*10^16/D.R := by
  have p := r.Np
  have z := r.Rp
  have t := r.lp
  simp only [stock,massFee,squareFee,thinFee,sqWt,total,mom,sum_const,one_pow,div_one,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,size,← eq,sub_self,mul_zero,zero_add]
  rw [← r.eq,thin,scale]
  field_simp
  ring

theorem initial_bound (r : Ready D) (eq : D.N=(n:ℝ)) :
    D.bill (fun _ : Fin n => (1:ℝ)) n 1 ≤
      error D.a D.C D.R D.g + 1/D.N + 1/D.L := by
  have p := r.Np
  have c := r.Cp
  have l := r.lp
  have h : D.clock (D.N+D.N) ≤ tollScale*(2/D.C) := by
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact max_le (by positivity) (sub_le_self _ (by positivity))
  have x : D.N*(D.u+D.t) = exp (2-D.g)+1/D.N := by rw [u,t]; field_simp
  rw [bill,show size (Fin n) = D.N by simp [size,eq],main,initial_stock r eq,← eq,
    initial_wall r,fund,x,error]
  linarith only [h]

theorem result (r : Ready D) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (eq : D.N=(n:ℝ)) {L : Laws F n n} (p : ∀ i j, CeilLaw D.temp (L i j)) (y : F) :
    |pr (entries L) (fun X => pm X = y) - 1/size F| ≤
      error D.a D.C D.R D.g + 1/D.N + 1/D.L := by
  have z : Fits D (fun _ : Fin n => (1:ℝ)) := ⟨fun _ => le_rfl,by simp [total,eq]⟩
  have d := (induction_bound r odd g n z (L:=L)
    (fun i j x => (p i j x).trans (by linarith [edge_init D])) (Nat.add_zero n)).2 rfl y
  rw [Nat.cast_zero,zero_add] at d
  exact d.trans (initial_bound r eq)
