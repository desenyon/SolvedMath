module
public import L.Window
@[expose] public section
namespace Lag.Pack
def keep (i : ℕ) := i < 85 ∧ Nat.testBit 19649840941800148873248783 i = true
instance : DecidablePred keep := fun i => by unfold keep;infer_instance
abbrev Box := Ball keep

def gridX (i : ℕ) := (21661564617630182123560794069565108818574724983782567247287613441141621901513087988633207656128572528085523314673412367254734472 >>> (3*i)) % 8
def gridY (i : ℕ) := (199793431520229945843477972461976077594480397517472337273453443067527947997149486667169920823641879675323407037274056977079080551587232620723830784 >>> (3*i)) % 8
def gridZ (i : ℕ) := (314246497320614311929535208963372891048996743727295195075288773169840816837654320850076995330793077625737271613215221994850430543875538935141097376055296 >>> (3*i)) % 8

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem grid_add : ∀ i j : Fin 85, keep i → keep j →
    gridX (i.val+j.val) = gridX i+gridX j ∧
    gridY (i.val+j.val) = gridY i+gridY j ∧
    gridZ (i.val+j.val) = gridZ i+gridZ j := by decide +kernel

noncomputable section
def grid (x y z : ℝ) (i : ℕ) := x^gridX i * y^gridY i * z^gridZ i

theorem grid_model {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    Model keep (grid x y z) where
  idx := by
    intro i hi j hj
    have := hi.1
    have := hj.1
    unfold width
    omega
  val := by
    intro i hi j hj
    obtain ⟨h₁,h₂,h₃⟩ := grid_add ⟨i,hi.1⟩ ⟨j,hj.1⟩ hi hj
    simp only [grid,h₁,h₂,h₃,pow_add]
    ring
  unit := by decide
  start := by
    simp [grid,show gridX 0 = 0 by decide,show gridY 0 = 0 by decide,show gridZ 0 = 0 by decide]
  le := by
    intro i _
    rw [grid,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
    have px := pow_le_one₀ (abs_nonneg x) hx (n:=gridX i)
    have py := pow_le_one₀ (abs_nonneg y) hy (n:=gridY i)
    have pz := pow_le_one₀ (abs_nonneg z) hz (n:=gridZ i)
    exact (mul_le_of_le_one_right (by positivity) pz).trans
      ((mul_le_of_le_one_right (by positivity) py).trans px)

theorem grid_left (x y z : ℝ) : grid x y z 1 = x := by
  simp [grid,show gridX 1 = 1 by decide,show gridY 1 = 0 by decide,show gridZ 1 = 0 by decide]
theorem grid_mid (x y z : ℝ) : grid x y z 22 = y := by
  simp [grid,show gridX 22 = 0 by decide,show gridY 22 = 1 by decide,show gridZ 22 = 0 by decide]
theorem grid_right (x y z : ℝ) : grid x y z 28 = z := by
  simp [grid,show gridX 28 = 0 by decide,show gridY 28 = 0 by decide,show gridZ 28 = 1 by decide]
end
end Lag.Pack
