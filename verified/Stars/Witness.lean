import Stars.Rate
namespace Stars
open Finset

def seven : Host (Fin 7) (Fin 10) where
  a i := (![0,0,1,1,1,2,2,2,6,6] : Fin 10 → Fin 7) i
  b i := (![4,5,3,4,5,3,4,5,0,3] : Fin 10 → Fin 7) i
  loopless := by decide +kernel
  simple := by
    intro e f h
    have h' := Set.ext_iff.mp h ((![0,0,1,1,1,2,2,2,6,6] : Fin 10 → Fin 7) e)
    have k := Set.ext_iff.mp h ((![4,5,3,4,5,3,4,5,0,3] : Fin 10 → Fin 7) e)
    clear h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,true_or,or_true,eq_self_iff_true, true_iff] at h' k
    revert h' k; revert e f; decide +kernel

def eight : Host (Fin 8) (Fin 12) where
  a i := (![0,0,0,1,1,1,2,2,2,3,3,3] : Fin 12 → Fin 8) i
  b i := (![4,5,6,4,5,7,4,6,7,5,6,7] : Fin 12 → Fin 8) i
  loopless := by decide +kernel
  simple := by
    intro e f h
    have h' := Set.ext_iff.mp h ((![0,0,0,1,1,1,2,2,2,3,3,3] : Fin 12 → Fin 8) e)
    have k := Set.ext_iff.mp h ((![4,5,6,4,5,7,4,6,7,5,6,7] : Fin 12 → Fin 8) e)
    clear h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,true_or,or_true,eq_self_iff_true, true_iff] at h' k
    revert h' k; revert e f; decide +kernel

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
theorem count7 : seven.count = 194 := by decide +kernel
theorem count8 : eight.count = 450 := by decide +kernel
end Stars
