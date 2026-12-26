module
public import K.Expand
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset Equiv
open scoped ComplexOrder
def core : Sq 4 →ₗ[ℂ] Sq 4 := block 1 J4 1

def data : Tensor ℤ 4 := fun a b i j =>
  (((0x55655556455555515555555554595555551554559555595556515555555555555555555555554595556555565515545555556515555555554555555195555955 : ℕ) >>> (2*(64*a.val+16*b.val+4*i.val+j.val)) % 4 : ℕ) : ℤ) - 1

set_option maxHeartbeats 2000000 in
theorem data_ok : ∀ a b i j : J, blockZ 1 J4 1 a b i j = data a b i j := by decide +kernel

theorem core_eq (a b i j : J) : coeff core a b i j = (data a b i j : ℂ) := by
  rw [core,block_entry,data_ok]

theorem core_pos {X : Sq 4} (hx : X.PosSemidef) : (core X).PosSemidef :=
  block_psd _ _ j4_ok hx

theorem core_value : gamma (coeff core) = 24 := by
  rw [show coeff core = _ from funext fun a => funext fun b => funext fun i => funext (core_eq a b i),
    evalT_eq,show evalT data = 24 by decide +kernel]
  norm_num

set_option maxHeartbeats 3000000 in
theorem adj_data : ∀ a b i j : J,
    evalT (n:=3) (fun x y r s => data (drop a x) (drop b y) (drop i r) (drop j s)) =
    4 * pm a * pm b * pm i * pm j * data a b i j := by decide +kernel

theorem adj_core (a b i j : J) :
    gamma (fun x y r s : I => coeff core (drop a x) (drop b y) (drop i r) (drop j s)) =
    4 * (pm a:ℂ) * pm b * pm i * pm j * coeff core a b i j := by
  simp only [core_eq]
  rw [evalT_eq,adj_data]
  push_cast
  rfl
end Slice
