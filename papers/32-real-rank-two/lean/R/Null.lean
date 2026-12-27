module
public import R.Join
@[expose] public section
noncomputable section
namespace Plane
open Finset

theorem coeff_symm (near : Bool) (e u v : ℕ) :
    coeff near e u v = coeff near e v u := by
  by_cases h : u = v
  · rw [h]
  simp only [coeff,defect,off,h,Ne.symm h,ite_false,add_comm v u,add_comm (v-u) (u-v)]

@[simp] theorem hc0 : hc 0 = 0 := by norm_num [hc,show hh 0 = (0,0) by decide]
@[simp] theorem hc1 : hc 1 = 0 := by norm_num [hc,show hh 1 = (0,0) by decide]
@[simp] theorem hc2 : hc 2 = 0 := by norm_num [hc,show hh 2 = (0,0) by decide]
@[simp] theorem hc4 : hc 4 = 0 := by norm_num [hc,show hh 4 = (0,0) by decide]

theorem null (v : ℕ) : coeff true 0 0 v = sharp * coeff true 0 1 v := by
  by_cases h : 3 ≤ v
  · have aux : (v:ℝ) * fac (v-1) = fac v := by
      simpa [show v-1+1=v by omega,Nat.cast_sub (by omega : 1 ≤ v),sub_add_cancel]
        using (fac_succ (v-1)).symm
    simp only [coeff,defect,off,show (0:ℕ) ≠ v by omega,show (1:ℕ) ≠ v by omega,
      ite_false,zero_add,add_zero,zero_tsub,show 1-v=0 by omega,add_comm 1 v,Nat.sub_zero,
      Nat.add_sub_cancel,corr,ite_true,pow_zero,one_mul,aux]
    push_cast [Nat.cast_sub (by omega : 1 ≤ v)]
    unfold fac
    linarith [hc_step h]
  · interval_cases v <;> norm_num [coeff,defect,off,corr,diag,fac,Nat.factorial,hc3] <;>
      nlinarith [sharp_sq]

def moved (x : ℕ → ℝ) (u : ℕ) :=
  x u + (if u=1 then sharp*x 0 else 0) - (if u=0 then x 0 else 0)

theorem shift_eq {n : ℕ} (hn : 40 ≤ n) (y : ℕ → ℝ) (h : y 0 = sharp*y 1) (x : ℕ → ℝ) :
    ∑ u ∈ range n, y u * moved x u = ∑ u ∈ range n, y u * x u := by
  simp only [moved,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq',mem_range,show 1 < n by omega,show 0 < n by omega,ite_true,h]
  ring

theorem move_eq {n : ℕ} (hn : 40 ≤ n) (x : ℕ → ℝ) :
    qform (range n) (coeff true 0) (moved x) = qform (range n) (coeff true 0) x := by
  let A := coeff true 0
  change qform _ A _ = qform _ A _
  unfold qform
  trans ∑ i ∈ range n, ∑ j ∈ range n, A i j*moved x i*x j
  · refine sum_congr rfl fun i _ => shift_eq hn (fun j => A i j * moved x i) ?_ x
    dsimp [A]
    rw [coeff_symm _ _ i 0,coeff_symm _ _ i 1,null,mul_assoc]
  · rw [sum_comm,sum_comm (s:=range n) (t:=range n) (f:=fun i j => A i j * x i * x j)]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_right_comm (A _ j) _ (x j)]
    exact shift_eq hn (fun i => A i j*x j) (by dsimp [A]; rw [null,mul_assoc]) x

theorem coeff_pos (near : Bool) {e n : ℕ} (he : e ≤ 1) (hn : 40 ≤ n)
    (x : ℕ → ℝ) : 0 ≤ qform (range n) (coeff near e) x := by
  by_cases h : near = true ∧ e = 0
  · rcases h with ⟨rfl,rfl⟩
    rw [←move_eq hn]
    exact restricted _ he hn _ fun _ _ => by simp [moved]
  · exact restricted _ he hn _ fun a b => (h ⟨a,b⟩).elim
end Plane
