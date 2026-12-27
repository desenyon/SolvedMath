module
public import L.Compact
public import L.Integral

@[expose] public section
noncomputable section
namespace Lag
open Set MeasureTheory Finset Matrix Filter Topology
open scoped Kronecker

theorem pate_scale {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (a : ℝ) (k : ℕ) :
    pate (a • M) k = (a^m)^k * pate M k := by
  have h : (ones k ⊗ₖ (a • M)) = a • (ones k ⊗ₖ M) := by
    ext i j
    simp [ones,kroneckerMap_apply]
  rw [pate,pate,h,permanent_smul,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.mul_comm k m,pow_mul,mul_div_assoc]

theorem pate_ct (m k : ℕ) : Continuous (fun q => pate (shifted m 1 q) k) := by
  simp only [pate,permanent,kroneckerMap_apply,shifted,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]
  fun_prop

def Interior (m : ℕ) := ∀ q : ℝ, 0 < 1 + m*q → Admissible (pate (shifted m 1 q))

variable {m : ℕ}
theorem Interior.endpoint (h : Interior m) (hm : 4 ≤ m) :
    Admissible (pate (shifted m 1 (-1/m))) := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  apply admissible_limit (g:=fun q => pate (shifted m 1 q)) (l:=𝓝[>] (-1/m:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have ht : -1 < q*m := (div_lt_iff₀ hp).mp hq
    apply h
    nlinarith
  · intro k
    exact (pate_ct m k).continuousAt.continuousWithinAt

theorem Interior.equi (h : Interior m) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    Stieltjes (pate (shifted m a b)) := by
  have e : shifted m a b = a • shifted m 1 (b/a) := by
    unfold shifted
    rw [smul_add,one_smul,smul_smul,mul_div_cancel₀ _ ha.ne']
  rw [e]
  apply pate_stieltjes
  simp_rw [show pate (a • shifted m 1 (b/a)) =
    fun k => (a^m)^k * pate (shifted m 1 (b/a)) k from funext (pate_scale _ a)]
  exact (h _ (by positivity)).scale _ (by positivity)

theorem Interior.simplex (h : Interior m) (hm : 4 ≤ m) :
    Stieltjes (pate (Lag.simplex m)) := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have ht : 0 < (m:ℝ)-1 := by linarith
  let a : ℝ := m/(m-1:ℝ)
  have ha : 0 < a := div_pos hp ht
  have e : Lag.simplex m = a • shifted m 1 (-1/m) := by
    ext i j
    simp [Lag.simplex,shifted,Matrix.one_apply,ones,a]
    split_ifs <;> field_simp <;> ring
  rw [e]
  apply pate_stieltjes
  rw [show pate (a • shifted m 1 (-1/m)) =
    fun k => (a^m)^k * pate (shifted m 1 (-1/m)) k from funext (pate_scale _ a)]
  exact (h.endpoint hm).scale _ (by positivity)
end Lag
