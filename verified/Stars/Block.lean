import Stars.Count
namespace Stars
open Finset
abbrev B3 := Fin 3
def block : Host (B3 ⊕ B3) (B3 × B3) where
  a e := .inl e.1
  b e := .inr e.2
  loopless _ := by simp
  simple e f h := by
    have a := Set.ext_iff.mp h (Sum.inl e.1)
    have b := Set.ext_iff.mp h (Sum.inr e.2)
    simp at a b
    exact Prod.ext a b
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem block_count : block.count = 102 := by decide +kernel
end Stars
