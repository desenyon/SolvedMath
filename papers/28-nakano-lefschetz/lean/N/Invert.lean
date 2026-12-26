module
public import N.Energy
@[expose] public section
noncomputable section
namespace Nakano
open Matrix Finset
variable {B C : Form}

theorem off (h : Positive 1 B C) (g : Positive 1 Bᴴ C)
    (x : Vec) (hx : dist B C *ᵥ x = 0) (i : I) :
    x = Pi.single i (∑ j, x j) := by
  have hl : x ᵥ* dist B C = 0 := by
    funext j
    change _ = (0 : Vec) j
    rw [← hx]
    simp only [vecMul,mulVec,dotProduct]
    exact sum_congr rfl fun k _ => by rw [symm B C k j,mul_comm]
  by_contra hne
  have hs : ∑ j, (x - Pi.single i (∑ k,x k) : Vec) j = 0 := by
    simp [sum_sub_distrib,Pi.single_apply]
  have hv := strict h g _ hs (sub_ne_zero.mpr hne)
  rw [mulVec_sub,hx,sub_dotProduct,dotProduct_sub,dotProduct_zero,dotProduct_mulVec,hl,zero_dotProduct] at hv
  simp [mulVec_single,hollow] at hv

theorem nonsing (h : Positive 1 B C) (g : Positive 1 Bᴴ C) :
    (dist B C).det ≠ 0 := by
  intro he
  obtain ⟨x,hx,hv⟩ := exists_mulVec_eq_zero_iff.mpr he
  apply hx
  funext j
  by_cases e : j=0
  · rw [off h g x hv 1,e]; simp
  · rw [off h g x hv 0]; simp [e]

def reflect (W : Mat) : Mat :=
  !![0,W 2 3,W 1 3,W 1 2; W 2 3,0,W 0 3,W 0 2; W 1 3,W 0 3,0,W 0 1; W 1 2,W 0 2,W 0 1,0]

set_option maxHeartbeats 1000000 in
theorem switch (B C : Form) : (reflect (dist B C)).det = (dist B C).det := by
  simp only [det_succ_row_zero (n:=3),det_fin_three,submatrix_apply]
  norm_num [Fin.sum_univ_succ,Fin.succAbove,reflect,hollow]
  simp only [symm B C 3 0,symm B C 3 1,symm B C 3 2,symm B C 2 1,symm B C 2 0,symm B C 1 0]
  ring
end Nakano
